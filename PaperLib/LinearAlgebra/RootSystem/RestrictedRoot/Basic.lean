module

public import PaperLib.LinearAlgebra.RootSystem.NonReduced
public import PaperLib.LinearAlgebra.RootSystem.WeightLattice
public import TauCeti.LinearAlgebra.RootSystem.RootLength
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Strong Orthogonality, Coroot Lattice Minimality, and Root Involution Objects

This module develops the foundational infrastructure for involutions of root pairings and
restricted root systems:
* **Strong orthogonality, long/short roots, and the highest short root**: symmetry, orthogonality,
  Bourbaki maximal-root uniqueness, Weyl transitivity on equal-length roots, and the strongly
  orthogonal long-root decomposition of short roots in non-simply-laced non-`G₂` root pairings.
* **Global minimality of the highest coroot**: `Θ^∨` (and `Θ_Q^∨` for non-reduced systems) is the
  unique minimal nonzero dominant element of the coroot lattice `Q^∨` under the positive coroot
  cone ordering, together with a sharpness witness showing `0` fails minimality only by vanishing.
* **Root involutions, restricted roots, and restricted coroots**: the central negation automorphism
  `-id_P`, normal root involutions, anti-fixed weight and coweight submodules `(M^{-σ}, N^{-σ})`,
  restricted roots `ᾱᵢ`, half-projected restricted roots, restricted coroots `ᾱᵢ^∨`, and
  unmultipliable restricted coroots `α̂ᵢ^∨`.

## Main declarations
* `RootPairing.AreStronglyOrthogonal`: strong orthogonality `αᵢ ± αⱼ ∉ R`, `αᵢ ≠ ±αⱼ`.
* `RootPairing.Base.highestShortRoot`: the highest short root `θ` relative to a base and a
  root-positive form.
* `RootPairing.Base.exists_areStronglyOrthogonal_longRoots_of_isShortRoot`: every short root is half
  the sum of two strongly orthogonal long roots in non-simply-laced non-`G₂` root pairings.
* `RootPairing.Base.sub_coroot_highestRoot_mem_posRootCone_flip`: global minimality of `Θ^∨` in the
  coroot lattice `P.corootSpan ℤ`.
* `RootPairing.sub_coroot_highestRoot_unmultipliable_mem_posRootCone`: global minimality of `Θ_Q^∨`
  for possibly non-reduced crystallographic root systems.
* `RootPairing.negAut`, `RootPairing.IsRootInvolution`, `RootPairing.IsNormalInvolution`:
  involutive automorphisms of a root pairing and normality.
* `RootPairing.antiFixedWeightSubmodule`, `RootPairing.antiFixedCoweightSubmodule`,
  `RootPairing.restrictedRoot`, `RootPairing.restrictedRootSet`, `RootPairing.restrictedCoroot`,
  `RootPairing.unmultipliableRestrictedCoroot`: restricted root and coroot objects on
  `(M^{-σ}, N^{-σ})`.
-/

public section

open Function Module Set Submodule

noncomputable section

namespace RootPairing

/-! ### 1. Strong Orthogonality, Long and Short Roots, and Highest Short Root -/

section Helpers

lemma two_smul_root_ne_zero {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (i : ι) : (2 : R) • P.root i ≠ 0 := fun h ↦ by
  have hp : P.toLinearMap ((2 : R) • P.root i) (P.coroot i) = 0 := by rw [h]; simp
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, root_coroot_eq_pairing, pairing_same] at hp
  exact absurd (Int.cast_injective (α := R)
    (by push_cast; linear_combination hp : ((4 : ℤ) : R) = ((0 : ℤ) : R))) (by decide)

lemma two_smul_root_notMem_range {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsReduced] (i : ι) : (2 : R) • P.root i ∉ range P.root := by
  rintro ⟨k, hk⟩
  have hli : LinearIndependent R ![P.root k, P.root i] := by
    refine IsReduced.linearIndependent P (fun heq ↦ P.ne_zero i ?_) (fun heq ↦ ?_)
    · have h1 : ((2 : R) - 1) • P.root i = 0 := by rw [sub_smul, one_smul, ← hk, heq, sub_self]
      rwa [show (2 : R) - 1 = 1 by norm_num, one_smul] at h1
    · have h3 : (3 : R) • P.root i = 0 := by
        rw [show (3 : R) = 2 + 1 by norm_num, add_smul, one_smul, ← hk, heq, neg_add_cancel]
      have hp : P.toLinearMap ((3 : R) • P.root i) (P.coroot i) = 0 := by rw [h3]; simp
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, root_coroot_eq_pairing, pairing_same] at hp
      exact absurd (Int.cast_injective (α := R)
        (by push_cast; linear_combination hp : ((6 : ℤ) : R) = ((0 : ℤ) : R))) (by decide)
  have h0 := (Fintype.linearIndependent_iff.mp hli) ![1, -2] <| by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_smul, neg_smul, hk]; abel
  exact absurd (h0 0) (by simp)

private lemma intCast_pairingIn_eq {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (S : Type*)
    [CommRing S] [Algebra S R] [FaithfulSMul S R] [P.IsCrystallographic] [P.IsValuedIn S]
    (a b : ι) : (P.pairingIn ℤ a b : S) = P.pairingIn S a b :=
  FaithfulSMul.algebraMap_injective S R <| by
    rw [algebraMap_pairingIn, map_intCast, ← P.algebraMap_pairingIn ℤ]; simp

end Helpers

section StrongOrthogonality

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- Two root indices `i` and `j` are **strongly orthogonal** when neither `αᵢ + αⱼ` nor `αᵢ - αⱼ`
is a root and `αᵢ ≠ ±αⱼ`. -/
def AreStronglyOrthogonal (i j : ι) : Prop :=
  P.root i + P.root j ∉ range P.root ∧ P.root i - P.root j ∉ range P.root ∧
    P.root i ≠ P.root j ∧ P.root i ≠ -P.root j

/-- Definitional unfolding of `RootPairing.AreStronglyOrthogonal`. -/
lemma areStronglyOrthogonal_def (i j : ι) :
    P.AreStronglyOrthogonal i j ↔
      P.root i + P.root j ∉ range P.root ∧ P.root i - P.root j ∉ range P.root ∧
        P.root i ≠ P.root j ∧ P.root i ≠ -P.root j := (Iff.rfl)

variable {P}

/-- Strong orthogonality is symmetric in `i` and `j`. -/
theorem AreStronglyOrthogonal.symm {i j : ι} (h : P.AreStronglyOrthogonal i j) :
    P.AreStronglyOrthogonal j i := by
  refine ⟨by simpa [add_comm] using h.1, ?_, h.2.2.1.symm, fun e ↦ h.2.2.2 (by rw [e, neg_neg])⟩
  rintro ⟨k, hk⟩; let := P.indexNeg
  exact h.2.1 ⟨-k, by rw [indexNeg_neg, root_reflectionPerm, reflection_apply_self, hk]; abel⟩

/-- Symmetry of `RootPairing.AreStronglyOrthogonal` as an equivalence. -/
theorem areStronglyOrthogonal_comm {i j : ι} :
    P.AreStronglyOrthogonal i j ↔ P.AreStronglyOrthogonal j i :=
  ⟨AreStronglyOrthogonal.symm, AreStronglyOrthogonal.symm⟩

/-- Strongly orthogonal root indices are distinct. -/
lemma AreStronglyOrthogonal.ne {i j : ι} (h : P.AreStronglyOrthogonal i j) : i ≠ j :=
  fun hij ↦ h.2.2.1 (congrArg P.root hij)

/-- Strongly orthogonal roots satisfy `P.root i ≠ -P.root j`. -/
lemma AreStronglyOrthogonal.root_ne_neg {i j : ι} (h : P.AreStronglyOrthogonal i j) :
    P.root i ≠ -P.root j := h.2.2.2

/-- Strong orthogonality is preserved by equivalences of root pairings. -/
theorem AreStronglyOrthogonal.map {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {Q : RootPairing ι₂ R M₂ N₂} (e : P.Equiv Q) {i j : ι}
    (h : P.AreStronglyOrthogonal i j) :
    Q.AreStronglyOrthogonal (e.indexEquiv i) (e.indexEquiv j) := by
  refine ⟨fun ⟨k, hk⟩ ↦ h.1 ⟨e.indexEquiv.symm k, e.weightEquiv.injective <| by
      simpa [Equiv.weightEquiv_apply, map_add, Hom.root_weightMap_apply] using hk⟩,
    fun ⟨k, hk⟩ ↦ h.2.1 ⟨e.indexEquiv.symm k, e.weightEquiv.injective <| by
      simpa [Equiv.weightEquiv_apply, map_sub, Hom.root_weightMap_apply] using hk⟩,
    fun heq ↦ h.2.2.1 <| e.weightEquiv.injective <| by
      simpa [Equiv.weightEquiv_apply, Hom.root_weightMap_apply] using heq,
    fun heq ↦ h.2.2.2 <| e.weightEquiv.injective <| by
      simpa [Equiv.weightEquiv_apply, map_neg, Hom.root_weightMap_apply] using heq⟩

/-- Strongly orthogonal roots pair to zero in `ℤ`: `P.pairingIn ℤ i j = 0`. -/
theorem AreStronglyOrthogonal.pairingIn_eq_zero [CharZero R] [IsDomain R] [Finite ι]
    [P.IsCrystallographic] {i j : ι} (h : P.AreStronglyOrthogonal i j) :
    P.pairingIn ℤ i j = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact h.1 (P.root_add_root_mem_of_pairingIn_neg hneg h.2.2.2)
  · exact h.2.1 (P.root_sub_root_mem_of_pairingIn_pos hpos h.ne)

end StrongOrthogonality

section RootLengths

variable {ι R S M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [CommRing S] [LinearOrder S] [Algebra S R] [FaithfulSMul S R] [Module S M]
  [IsScalarTower S R M] (P : RootPairing ι R M N) [P.IsValuedIn S]

/-- A root index `i` is **long** with respect to a root-positive form `B`. -/
def IsLongRoot (B : P.RootPositiveForm S) (i : ι) : Prop := ∀ j, B.rootLength j ≤ B.rootLength i

/-- Definitional unfolding of `RootPairing.IsLongRoot`. -/
lemma isLongRoot_def (B : P.RootPositiveForm S) (i : ι) :
    P.IsLongRoot B i ↔ ∀ j, B.rootLength j ≤ B.rootLength i := (Iff.rfl)

/-- A root index `i` is **short** with respect to a root-positive form `B`. -/
def IsShortRoot (B : P.RootPositiveForm S) (i : ι) : Prop := ∀ j, B.rootLength i ≤ B.rootLength j

/-- Definitional unfolding of `RootPairing.IsShortRoot`. -/
lemma isShortRoot_def (B : P.RootPositiveForm S) (i : ι) :
    P.IsShortRoot B i ↔ ∀ j, B.rootLength i ≤ B.rootLength j := (Iff.rfl)

/-- A short root exists whenever `ι` is finite and nonempty. -/
theorem exists_isShortRoot [Finite ι] [Nonempty ι] (B : P.RootPositiveForm S) :
    ∃ i : ι, P.IsShortRoot B i := Finite.exists_min B.rootLength

variable {P}

lemma rootLength_reflectionPerm (B : P.RootPositiveForm S) (k i : ι) :
    B.rootLength (P.reflectionPerm k i) = B.rootLength i :=
  FaithfulSMul.algebraMap_injective S R <| by
    simp only [RootPositiveForm.algebraMap_rootLength, root_reflectionPerm]
    exact B.isOrthogonal_reflection k (P.root i) (P.root i)

lemma rootLength_weylGroupToPerm (B : P.RootPositiveForm S) (w : P.weylGroup) (i : ι) :
    B.rootLength (P.weylGroupToPerm w i) = B.rootLength i := by
  rcases w with ⟨g, hg⟩
  induction hg using weylGroup.induction generalizing i with
  | mem k => exact P.rootLength_reflectionPerm B k i
  | one => rfl
  | mul x y hx hy ihx ihy =>
    exact (ihx (P.weylGroupToPerm ⟨y, hy⟩ i)).trans (ihy i)

@[simp] lemma isLongRoot_reflectionPerm (B : P.RootPositiveForm S) (k i : ι) :
    P.IsLongRoot B (P.reflectionPerm k i) ↔ P.IsLongRoot B i := by simp [IsLongRoot]

@[simp] lemma isShortRoot_reflectionPerm (B : P.RootPositiveForm S) (k i : ι) :
    P.IsShortRoot B (P.reflectionPerm k i) ↔ P.IsShortRoot B i := by simp [IsShortRoot]

lemma isLongRoot_weylGroupToPerm (B : P.RootPositiveForm S) (w : P.weylGroup) (i : ι) :
    P.IsLongRoot B (P.weylGroupToPerm w i) ↔ P.IsLongRoot B i := by
  simp only [IsLongRoot, rootLength_weylGroupToPerm]

lemma isShortRoot_weylGroupToPerm (B : P.RootPositiveForm S) (w : P.weylGroup) (i : ι) :
    P.IsShortRoot B (P.weylGroupToPerm w i) ↔ P.IsShortRoot B i := by
  simp only [IsShortRoot, rootLength_weylGroupToPerm]

omit [FaithfulSMul S R] [Module S M] [IsScalarTower S R M] in
lemma form_add_self (B : P.RootPositiveForm S) (x y : M) :
    B.form (x + y) (x + y) = B.form x x + 2 * B.form x y + B.form y y := by
  have hsymm := B.symm.eq x y; rw [RingHom.id_apply] at hsymm
  simp only [map_add, LinearMap.add_apply, hsymm]; ring

end RootLengths

namespace Base

section HighestShortAndOrbits

variable {ι R S M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [CommRing S] [LinearOrder S] [Algebra S R] [FaithfulSMul S R]
  [Module S M] [IsScalarTower S R M] {P : RootPairing ι R M N} [P.IsValuedIn S]
  [CharZero R] [Finite ι]

/-- **Bourbaki maximal-root uniqueness**: in an irreducible reduced crystallographic root pairing,
any positive root `j` to which no simple root can be added equals `b.highestRoot`. -/
theorem eq_highestRoot_of_forall_root_add_notMem [Nonempty ι] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base) {j : ι}
    (hj : b.IsPos j) (hadd : ∀ k ∈ b.support, P.root j + P.root k ∉ range P.root) :
    j = b.highestRoot := by
  by_contra hne
  have hdom : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ j k :=
    fun k hk ↦ b.pairingIn_nonneg_of_forall_root_add_root_notMem hj hadd hk
  obtain ⟨f, hfpos, hfj⟩ := b.exists_root_eq_sum_nat_of_forall_root_add_root_notMem hj hadd
  obtain ⟨k₀, hk₀, hθpos⟩ := b.isPos_highestRoot.exists_mem_support_pos_pairingIn
  have hnonneg : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ k b.highestRoot := fun k hk ↦ by
    simpa using (P.pairingIn_lt_zero_iff ℤ (i := k) (j := b.highestRoot)).not.mpr
      (b.pairingIn_highestRoot_nonneg hk).not_gt
  have hjθ : 0 < P.pairingIn ℤ j b.highestRoot := by
    classical
    rw [pairingIn_eq_sum_of_root_eq_sum (f := fun k ↦ (f k : ℤ)) (by simpa using hfj),
      ← Finset.add_sum_erase _ _ hk₀]
    exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hfpos k₀ hk₀) hθpos)
      (Finset.sum_nonneg fun k hk ↦
        mul_nonneg (by positivity) (hnonneg k (Finset.mem_of_mem_erase hk)))
  obtain ⟨m₀, hm₀⟩ := P.root_sub_root_mem_of_pairingIn_pos
    ((P.zero_lt_pairingIn_iff' ℤ).mp hjθ) (Ne.symm hne)
  have hm₀_pos : b.IsPos m₀ := b.isPos_iff'.mpr <| by
    have := b.height_lt_height_highestRoot hne; have := b.height_sub hm₀; omega
  let T : Set ι := {m | b.IsPos m ∧ P.root j + P.root m ∈ range P.root}
  obtain ⟨m, ⟨hm_pos, γ, hγ⟩, hmin⟩ := Set.exists_min_image T b.height T.toFinite
    ⟨m₀, hm₀_pos, b.highestRoot, by rw [hm₀]; abel⟩
  have hm_ns : m ∉ b.support := fun hms ↦ hadd m hms ⟨γ, hγ⟩
  obtain ⟨k, hk_supp, hk_pos'⟩ := hm_pos.exists_mem_support_pos_pairingIn
  have hk_pos : 0 < P.pairingIn ℤ m k := (P.zero_lt_pairingIn_iff' ℤ).mp hk_pos'
  obtain ⟨m₁, hm₁⟩ := P.root_sub_root_mem_of_pairingIn_pos hk_pos (fun h ↦ hm_ns (h ▸ hk_supp))
  have hm₁_pos : b.IsPos m₁ := (IsPos.or_neg b m₁).resolve_right fun h ↦ by
    let := P.indexNeg; have hh := b.height_sub hm₁; rw [b.height_one_of_mem_support hk_supp] at hh
    have hm_ge := b.isPos_iff.mp hm_pos; have hm₁_neg := b.isPos_iff.mp h
    rw [b.height_reflectionPerm_self] at hm₁_neg; omega
  have hγk_pos : 0 < P.pairingIn ℤ γ k := by
    have hR : P.pairing γ k = P.pairing j k + P.pairing m k := by
      rw [← P.root_coroot_eq_pairing, hγ, map_add, LinearMap.add_apply,
        root_coroot_eq_pairing, root_coroot_eq_pairing]
    have hZ : P.pairingIn ℤ γ k = P.pairingIn ℤ j k + P.pairingIn ℤ m k := Int.cast_injective
      (α := R) (by simp only [Int.cast_add, ← Int.coe_castRingHom, ← algebraMap_int_eq,
        P.algebraMap_pairingIn, hR])
    have := hdom k hk_supp; omega
  have hγk_ne : γ ≠ k := fun h ↦ by
    subst h; have hh := b.height_add hγ; rw [b.height_one_of_mem_support hk_supp] at hh
    have := b.isPos_iff.mp hj; have := b.isPos_iff.mp hm_pos; omega
  obtain ⟨γ₁, hγ₁⟩ := P.root_sub_root_mem_of_pairingIn_pos hγk_pos hγk_ne
  have hlt : b.height m₁ < b.height m := by
    rw [b.height_sub hm₁, b.height_one_of_mem_support hk_supp]; omega
  exact hlt.not_ge (hmin m₁ ⟨hm₁_pos, γ₁, by rw [hγ₁, hγ, hm₁]; abel⟩)

/-- A dominant root in a crystallographic root pairing is positive. -/
theorem isPos_of_forall_pairingIn_nonneg [P.IsCrystallographic] (b : P.Base) {i : ι}
    (hdom : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ i k) : b.IsPos i := by
  have : Fintype ι := Fintype.ofFinite ι; by_contra hneg; let := P.indexNeg
  obtain ⟨c, -, hc⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
    ((TauCeti.mem_posRoots P b (-i)).mpr ((IsPos.neg_iff_not b i).mpr hneg))
  have h0 : ∀ k ∈ b.support, P.pairingIn ℤ (-i) k ≤ 0 := fun k hk ↦ by
    have hp : P.pairing (-i) k = -P.pairing i k := by
      rw [← P.root_coroot_eq_pairing, ← P.root_coroot_eq_pairing, indexNeg_neg,
        root_reflectionPerm, reflection_apply_self, map_neg, LinearMap.neg_apply]
    have hZ : P.pairingIn ℤ (-i) k = -P.pairingIn ℤ i k := Int.cast_injective (α := R)
      (by simp only [Int.cast_neg, ← Int.coe_castRingHom, ← algebraMap_int_eq,
        P.algebraMap_pairingIn, hp])
    have := hdom k hk; omega
  let B := P.posRootForm ℤ
  have hS : 2 * B.rootLength (-i) =
      ∑ k ∈ b.support, (c k : ℤ) * P.pairingIn ℤ (-i) k * B.rootLength k := by
    apply FaithfulSMul.algebraMap_injective ℤ R
    simp only [map_mul, map_ofNat, map_sum, map_natCast, B.algebraMap_rootLength,
      P.algebraMap_pairingIn ℤ, mul_assoc, ← B.two_mul_apply_root_root]
    calc 2 * B.form (P.root (-i)) (P.root (-i))
        = 2 * B.form (P.root (-i)) (∑ k ∈ b.support, c k • P.root k) := by rw [← hc]
      _ = _ := by
          simp only [map_sum, map_nsmul, nsmul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hle : 2 * B.rootLength (-i) ≤ 0 := hS ▸ Finset.sum_nonpos fun k hk ↦
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (h0 k hk)) (B.rootLength_pos k).le
  have := B.rootLength_pos (-i); omega

private lemma exists_pos_nat_of_forall_pairingIn_nonneg [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (b : P.Base) {u : ι}
    (hu : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ u k) :
    ∃ f : ι → ℕ, (∀ k ∈ b.support, 0 < f k) ∧ P.root u = ∑ k ∈ b.support, f k • P.root k := by
  classical
  obtain ⟨f, -, hf⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
    ((TauCeti.mem_posRoots P b u).mpr (b.isPos_of_forall_pairingIn_nonneg hu))
  refine ⟨f, fun k hk ↦ ?_, hf⟩
  obtain ⟨k₀, hk₀, hpos⟩ : ∃ k₀ ∈ b.support, 0 < f k₀ := by
    by_contra! H
    exact P.ne_zero u <| hf.trans <| Finset.sum_eq_zero fun m hm ↦ by
      rw [Nat.le_zero.mp (H m hm), zero_smul]
  have hfz : P.root u = ∑ m ∈ b.support, (f m : ℤ) • P.root m := by simpa using hf
  refine b.induction_on_cartanMatrix (fun m : b.support ↦ 0 < f m) (i := ⟨k₀, hk₀⟩)
    (j := ⟨k, hk⟩) hpos fun ⟨l, hl⟩ ⟨m, hm⟩ hfl hlm ↦ ?_
  by_contra! hfm; replace hfm : f m = 0 := by simpa using hfm
  have hlm' : l ≠ m := by rintro rfl; dsimp at hfl; omega
  have hneg : P.pairingIn ℤ l m < 0 := lt_of_le_of_ne (b.pairingIn_le_zero_of_ne hlm' hl hm) <| by
    simpa [cartanMatrix, cartanMatrixIn_def] using
      (b.cartanMatrix_apply_eq_zero_iff_symm (i := ⟨m, hm⟩) (j := ⟨l, hl⟩)).not.mp hlm
  refine (hu m hm).not_gt ?_
  rw [pairingIn_eq_sum_of_root_eq_sum hfz, ← Finset.add_sum_erase _ _ hl]
  refine add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by exact_mod_cast hfl) hneg)
    (Finset.sum_nonpos fun x hx ↦ ?_)
  obtain ⟨-, hx⟩ := Finset.mem_erase.mp hx
  rcases eq_or_ne x m with rfl | hxm
  · simp [hfm]
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (b.pairingIn_le_zero_of_ne hxm hx hm)

/-- **Dominant equal-length uniqueness**: two dominant roots of equal squared length with respect
to a root-positive form `B` coincide. -/
theorem eq_of_forall_pairingIn_nonneg_of_rootLength_eq [IsStrictOrderedRing S] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)
    (B : P.RootPositiveForm S) {i j : ι} (hi : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ i k)
    (hj : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ j k) (hlen : B.rootLength i = B.rootLength j) :
    i = j := by
  by_contra hij
  obtain ⟨f, hfpos, hfi⟩ := b.exists_pos_nat_of_forall_pairingIn_nonneg hi
  obtain ⟨k₀, hk₀, hjk₀⟩ := (b.isPos_of_forall_pairingIn_nonneg hj).exists_mem_support_pos_pairingIn
  have hnonneg : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ k j := fun k hk ↦ by
    simpa using (P.pairingIn_lt_zero_iff ℤ (i := k) (j := j)).not.mpr (hj k hk).not_gt
  have hij_pos : 0 < P.pairingIn ℤ i j := by
    classical
    rw [pairingIn_eq_sum_of_root_eq_sum (f := fun k ↦ (f k : ℤ)) (by simpa using hfi),
      ← Finset.add_sum_erase _ _ hk₀]
    exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hfpos k₀ hk₀) hjk₀)
      (Finset.sum_nonneg fun k hk ↦
        mul_nonneg (by positivity) (hnonneg k (Finset.mem_of_mem_erase hk)))
  obtain ⟨m, hm⟩ := P.root_sub_root_mem_of_pairingIn_pos hij_pos hij
  have cone_contradiction : ∀ u v d : ι, (∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ u k) →
      (∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ v k) → B.rootLength u = B.rootLength v →
      P.root u - P.root v = P.root d → b.IsPos d → False := by
    intro u v d hu hv hluv hd hdpos
    obtain ⟨c, -, hc⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
      ((TauCeti.mem_posRoots P b d).mpr hdpos)
    have hp (a k : ι) : ((P.pairingIn ℤ a k : ℤ) : R) = P.pairing a k := by
      rw [← P.algebraMap_pairingIn ℤ]; simp
    have key : (0 : S) = ∑ k ∈ b.support,
        ((c k : S) * ((P.pairingIn ℤ u k + P.pairingIn ℤ v k : ℤ) : S)) * B.rootLength k := by
      calc (0 : S) = 2 * B.rootLength u - 2 * B.rootLength v := by rw [hluv, sub_self]
        _ = _ := by
          apply FaithfulSMul.algebraMap_injective S R
          have hsymm := B.symm.eq (P.root u) (P.root v); rw [RingHom.id_apply] at hsymm
          simp only [map_sub, map_mul, map_sum, map_add, map_natCast, map_intCast, map_ofNat,
            B.algebraMap_rootLength, Int.cast_add, hp, mul_assoc, add_mul,
            ← B.two_mul_apply_root_root]
          calc 2 * B.form (P.root u) (P.root u) - 2 * B.form (P.root v) (P.root v)
              = 2 * B.form (P.root u) (P.root d) + 2 * B.form (P.root v) (P.root d) := by
                rw [← hd]; simp only [map_sub]; rw [hsymm]; ring
            _ = _ := by
                rw [hc]; simp only [map_sum, map_nsmul, nsmul_eq_mul, Finset.mul_sum,
                  ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ mul_nonneg
      (mul_nonneg (by positivity) (by exact_mod_cast add_nonneg (hu k hk) (hv k hk)))
      (B.rootLength_pos k).le).mp key.symm
    have hd_len : 2 * B.rootLength d = 0 := by
      apply FaithfulSMul.algebraMap_injective S R
      simp only [map_mul, map_ofNat, map_zero, B.algebraMap_rootLength]
      calc 2 * B.form (P.root d) (P.root d)
          = 2 * B.form (P.root d) (∑ k ∈ b.support, c k • P.root k) := by rw [← hc]
        _ = ∑ k ∈ b.support, (c k : R) * (2 * B.form (P.root d) (P.root k)) := by
            simp only [map_sum, map_nsmul, nsmul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun k hk ↦ by
            by_cases hck : c k = 0
            · simp [hck]
            · have hz1 := (mul_eq_zero.mp (hterm_zero k hk)).resolve_right
                (B.rootLength_pos k).ne'
              have hz := (mul_eq_zero.mp hz1).resolve_left (by exact_mod_cast hck)
              have hsum0 : P.pairingIn ℤ u k + P.pairingIn ℤ v k = 0 := by exact_mod_cast hz
              have huk : P.pairingIn ℤ u k = 0 := by have := hu k hk; have := hv k hk; omega
              have hvk : P.pairingIn ℤ v k = 0 := by omega
              have hdk : P.pairing d k = 0 := by
                rw [← P.root_coroot_eq_pairing, ← hd, map_sub, LinearMap.sub_apply,
                  root_coroot_eq_pairing, root_coroot_eq_pairing,
                  ← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ, huk, hvk, sub_self]
              rw [B.two_mul_apply_root_root, hdk, zero_mul, mul_zero]
    exact (B.rootLength_pos d).ne' ((mul_eq_zero.mp hd_len).resolve_left two_ne_zero)
  rcases IsPos.or_neg b m with hmpos | hmneg
  · exact cone_contradiction i j m hi hj hlen hm.symm hmpos
  · let := P.indexNeg
    exact cone_contradiction j i (-m) hj hi hlen.symm
      (by rw [indexNeg_neg, root_reflectionPerm, reflection_apply_self, hm]; abel) hmneg

/-- **Weyl transitivity on equal-length roots**: in an irreducible reduced crystallographic root
pairing, two roots lie in the same `P.weylGroup`-orbit iff they have equal squared length under
any root-positive form `B`. -/
theorem exists_weylGroupToPerm_eq_iff_rootLength_eq [IsStrictOrderedRing S] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)
    (B : P.RootPositiveForm S) (i j : ι) :
    (∃ w : P.weylGroup, P.weylGroupToPerm w i = j) ↔ B.rootLength i = B.rootLength j := by
  refine ⟨fun ⟨w, hw⟩ ↦ by rw [← hw, P.rootLength_weylGroupToPerm], fun hlen ↦ ?_⟩
  have dom_rep (u : ι) : ∃ w : P.weylGroup,
      ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ (P.weylGroupToPerm w u) k := by
    let O : Set ι := range fun w : P.weylGroup ↦ P.weylGroupToPerm w u
    obtain ⟨v, ⟨w, rfl⟩, hmax⟩ := Set.exists_max_image O b.height O.toFinite ⟨u, 1, rfl⟩
    refine ⟨w, fun k hk ↦ ?_⟩; by_contra! hneg
    have hle : b.height (P.reflectionPerm k (P.weylGroupToPerm w u)) ≤
        b.height (P.weylGroupToPerm w u) := hmax _ ⟨weylGroup.ofIdx P k * w, rfl⟩
    rw [b.height_reflectionPerm_of_mem_support hk] at hle; omega
  obtain ⟨wi, hwi⟩ := dom_rep i; obtain ⟨wj, hwj⟩ := dom_rep j
  have heq := b.eq_of_forall_pairingIn_nonneg_of_rootLength_eq B hwi hwj
    (by rw [P.rootLength_weylGroupToPerm, P.rootLength_weylGroupToPerm, hlen])
  refine ⟨wj⁻¹ * wi, ?_⟩
  change (P.weylGroupToPerm wj)⁻¹ (P.weylGroupToPerm wi i) = j
  rw [heq]; exact (P.weylGroupToPerm wj).symm_apply_apply j

section Nonempty

variable [Nonempty ι] (b : P.Base) (B : P.RootPositiveForm S)

/-- The **highest short root** relative to `b` and `B`: a short root of maximal height. -/
def highestShortRoot : ι :=
  (Set.exists_max_image {i | P.IsShortRoot B i} b.height
    (Set.toFinite _) (P.exists_isShortRoot B)).choose

/-- `b.highestShortRoot B` is a short root. -/
theorem isShortRoot_highestShortRoot : P.IsShortRoot B (b.highestShortRoot B) :=
  (Set.exists_max_image {i | P.IsShortRoot B i} b.height
    (Set.toFinite _) (P.exists_isShortRoot B)).choose_spec.1

/-- Every short root has height at most that of `b.highestShortRoot B`. -/
theorem height_le_height_highestShortRoot {j : ι} (hj : P.IsShortRoot B j) :
    b.height j ≤ b.height (b.highestShortRoot B) :=
  (Set.exists_max_image {i | P.IsShortRoot B i} b.height
    (Set.toFinite _) (P.exists_isShortRoot B)).choose_spec.2 j hj

/-- `b.highestShortRoot B` is a positive root. -/
theorem isPos_highestShortRoot : b.IsPos (b.highestShortRoot B) := by
  let := P.indexNeg
  have h := b.height_le_height_highestShortRoot B
    (by simpa [indexNeg_neg] using b.isShortRoot_highestShortRoot B :
      P.IsShortRoot B (-b.highestShortRoot B))
  rw [height_reflectionPerm_self] at h; exact b.isPos_iff'.mpr (by omega)

/-- The highest root is a long root for every root-positive form. -/
theorem isLongRoot_highestRoot [IsStrictOrderedRing S] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] : P.IsLongRoot B b.highestRoot :=
  fun j ↦ b.rootLength_le_rootLength_highestRoot B j

/-- `b.highestShortRoot B` is dominant: it pairs nonnegatively with every simple coroot. -/
theorem pairingIn_highestShortRoot_nonneg [P.IsCrystallographic]
    (k : ι) (hk : k ∈ b.support) : 0 ≤ P.pairingIn ℤ (b.highestShortRoot B) k := by
  by_contra! hneg
  have h := b.height_le_height_highestShortRoot B
    ((P.isShortRoot_reflectionPerm B k _).mpr (b.isShortRoot_highestShortRoot B))
  rw [b.height_reflectionPerm_of_mem_support hk] at h; omega

/-- `b.highestShortRoot B` is the unique dominant short root. -/
theorem eq_highestShortRoot_of_isShortRoot_of_forall_pairingIn_nonneg [IsStrictOrderedRing S]
    [IsDomain R] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {j : ι}
    (hj : P.IsShortRoot B j) (hdom : ∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ j k) :
    j = b.highestShortRoot B :=
  b.eq_of_forall_pairingIn_nonneg_of_rootLength_eq B hdom (b.pairingIn_highestShortRoot_nonneg B)
    (le_antisymm (hj _) (b.isShortRoot_highestShortRoot B j))

/-- `b.highestShortRoot B` has strictly greater height than every other short root. -/
theorem height_lt_height_highestShortRoot [IsStrictOrderedRing S] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {j : ι}
    (hj : P.IsShortRoot B j) (hne : j ≠ b.highestShortRoot B) :
    b.height j < b.height (b.highestShortRoot B) := by
  refine lt_of_le_of_ne (b.height_le_height_highestShortRoot B hj) fun heq ↦ hne <|
    b.eq_highestShortRoot_of_isShortRoot_of_forall_pairingIn_nonneg B hj fun k hk ↦ ?_
  by_contra! hneg
  have hle := b.height_le_height_highestShortRoot B ((P.isShortRoot_reflectionPerm B k j).mpr hj)
  rw [b.height_reflectionPerm_of_mem_support hk, heq] at hle; omega

/-- Every short root lies in the Weyl orbit of `b.highestShortRoot B`. -/
theorem exists_weylGroupToPerm_highestShortRoot_eq [IsStrictOrderedRing S] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {j : ι} (hj : P.IsShortRoot B j) :
    ∃ w : P.weylGroup, P.weylGroupToPerm w (b.highestShortRoot B) = j :=
  (b.exists_weylGroupToPerm_eq_iff_rootLength_eq B _ j).mpr
    (le_antisymm (b.isShortRoot_highestShortRoot B j) (hj _))

private lemma dynkinType_rootLength_mem {t : TauCeti.DynkinType} (ht_ne_G2 : t ≠ .G2)
    (k : Fin t.rank) : t.rootLength k = 1 ∨ t.rootLength k = 2 := by
  cases t with
  | A _ | D _ | E6 | E7 | E8 => left; simp
  | B n => simp only [TauCeti.DynkinType.rootLength_B]; split_ifs <;> simp
  | C n => simp only [TauCeti.DynkinType.rootLength_C]; split_ifs <;> simp
  | F4 => simp only [TauCeti.DynkinType.rootLength_F4]; split_ifs <;> simp
  | G2 => exact absurd rfl ht_ne_G2

private lemma short_or_long_and_ratio_two [IsStrictOrderedRing S] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base) (B : P.RootPositiveForm S)
    (hnotSL : ∃ i₁ i₂ : ι, B.rootLength i₁ ≠ B.rootLength i₂)
    (hnotG2 : ∀ u v : ι, P.coxeterWeightIn ℤ u v ≠ 3) :
    (∀ i, P.IsShortRoot B i ∨ P.IsLongRoot B i) ∧
      (∀ i j, P.IsShortRoot B i → P.IsLongRoot B j → B.rootLength j = 2 * B.rootLength i) := by
  obtain ⟨t, ⟨ht, e, he⟩, -⟩ := (TauCeti.isFiniteType_cartanMatrix b).existsUnique_dynkinType
    (TauCeti.connected_diagramGraph_cartanMatrix b)
  have ht_ne_G2 : t ≠ .G2 := by
    rintro rfl; let u := e.symm ⟨0, by decide⟩; let v := e.symm ⟨1, by decide⟩
    have h1 : b.cartanMatrix u v = -1 := by
      rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, TauCeti.DynkinType.cartanMatrix_G2]
      rfl
    have h2 : b.cartanMatrix v u = -3 := by
      rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, TauCeti.DynkinType.cartanMatrix_G2]
      rfl
    exact hnotG2 u.1 v.1 (by change b.cartanMatrix u v * b.cartanMatrix v u = 3; rw [h1, h2]; rfl)
  obtain ⟨k₁, hk₁⟩ := TauCeti.DynkinType.exists_rootLength_eq_one ht
  let s₀ : S := B.rootLength (e.symm k₁).1
  have hs₀_pos : 0 < s₀ := B.rootLength_pos _
  have hscale (k : b.support) : B.rootLength k.1 = (t.rootLength (e k) : S) * s₀ := by
    refine b.induction_on_cartanMatrix
      (fun m : b.support ↦ B.rootLength m.1 = (t.rootLength (e m) : S) * s₀)
      (i := e.symm k₁) (j := k) (by simp [s₀, hk₁]) fun u v hu huv ↦ ?_
    have hne : (b.cartanMatrix u v : S) ≠ 0 :=
      Int.cast_ne_zero.mpr fun h ↦ huv (b.cartanMatrix_apply_eq_zero_iff_symm.mp h)
    have hB := B.pairingIn_mul_eq_pairingIn_mul_swap (S := S) u.1 v.1
    have hcast (x y : ι) : (P.pairingIn ℤ x y : S) = P.pairingIn S x y :=
      FaithfulSMul.algebraMap_injective S R <| by
        simp [← P.algebraMap_pairingIn ℤ]
    rw [← hcast u.1 v.1, ← hcast v.1 u.1] at hB
    change (b.cartanMatrix v u : S) * B.rootLength u.1 =
      (b.cartanMatrix u v : S) * B.rootLength v.1 at hB
    have hA : (b.cartanMatrix u v : S) * (t.rootLength (e v) : S) =
        (b.cartanMatrix v u : S) * (t.rootLength (e u) : S) := by
      rw [he u v, he v u]; exact_mod_cast t.cartanMatrix_mul_rootLength (e u) (e v)
    have hvu : (b.cartanMatrix v u : S) * B.rootLength u.1 =
        (b.cartanMatrix u v : S) * ((t.rootLength (e v) : S) * s₀) := by
      rw [hu]; linear_combination -s₀ * hA
    exact mul_left_cancel₀ hne (by linear_combination -hB + hvu)
  have hall_root (i : ι) : ∃ k : b.support, B.rootLength i = B.rootLength k.1 :=
    let ⟨k, hk, hwk⟩ := B.exists_mem_support_rootLength_eq b i; ⟨⟨k, hk⟩, hwk⟩
  have htwo_vals (i : ι) : B.rootLength i = s₀ ∨ B.rootLength i = 2 * s₀ := by
    obtain ⟨u, hu⟩ := hall_root i
    rw [hu, hscale u]
    rcases dynkinType_rootLength_mem ht_ne_G2 (e u) with h1 | h2
    · left; rw [h1]; simp
    · right; rw [h2]; simp
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : Fin t.rank, t.rootLength k₂ = 2 := by
    cases t with
    | B n =>
      have hn : 2 ≤ n := TauCeti.DynkinType.valid_B.mp ht
      exact ⟨⟨0, by simp; omega⟩, by simp; omega⟩
    | C n =>
      have hn : 3 ≤ n := TauCeti.DynkinType.valid_C.mp ht
      exact ⟨⟨n - 1, by simp; omega⟩, by simp; omega⟩
    | F4 => exact ⟨⟨0, by simp⟩, by simp⟩
    | G2 => exact absurd rfl ht_ne_G2
    | A _ | D _ | E6 | E7 | E8 =>
      exfalso; rcases hnotSL with ⟨i₁, i₂, hne⟩
      obtain ⟨u₁, hu₁⟩ := hall_root i₁; obtain ⟨u₂, hu₂⟩ := hall_root i₂
      exact hne (by rw [hu₁, hu₂, hscale u₁, hscale u₂]; simp)
  have hshort_iff (i) : P.IsShortRoot B i ↔ B.rootLength i = s₀ :=
    ⟨fun hi ↦ (htwo_vals i).resolve_right fun h2 ↦ by
      have hle := hi (e.symm k₁).1
      rw [h2, hscale (e.symm k₁), Equiv.apply_symm_apply, hk₁] at hle
      simp only [Int.cast_one, one_mul] at hle; linarith,
     fun hi j ↦ by rcases htwo_vals j with h1 | h2 <;> [rw [hi, h1]; (rw [hi, h2]; linarith)]⟩
  have hlong_iff (i) : P.IsLongRoot B i ↔ B.rootLength i = 2 * s₀ :=
    ⟨fun hi ↦ (htwo_vals i).resolve_left fun h1 ↦ by
      have hle := hi (e.symm k₂).1
      rw [h1, hscale (e.symm k₂), Equiv.apply_symm_apply, hk₂] at hle
      simp only [Int.cast_ofNat] at hle; linarith,
     fun hi j ↦ by rcases htwo_vals j with h1 | h2 <;> [(rw [hi, h1]; linarith); rw [hi, h2]]⟩
  exact ⟨fun i ↦ (htwo_vals i).imp (hshort_iff i).mpr (hlong_iff i).mpr,
    fun i j hi hj ↦ by rw [(hlong_iff j).mp hj, (hshort_iff i).mp hi]⟩

/-- **Strongly orthogonal long-root step (`prop:restricted-root-strong-orth-orbits` (3))**:
when `P.root γ = P.root θ + P.root k` for simple `k ∈ b.support` and long `γ`, `k` is short,
`⟨γ, k^∨⟩ = 2`, `s_k(γ) = θ - k`, and `γ`, `s_k(γ)` are strongly orthogonal long roots with
sum `2 • θ`. -/
theorem areStronglyOrthogonal_of_root_add_simple_isLongRoot
    [IsStrictOrderedRing S] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible]
    (hnotSL : ∃ i₁ i₂ : ι, B.rootLength i₁ ≠ B.rootLength i₂)
    (hnotG2 : ∀ u v : ι, P.coxeterWeightIn ℤ u v ≠ 3)
    {k γ : ι} (hγ : P.root γ = P.root (b.highestShortRoot B) + P.root k)
    (hγlong : P.IsLongRoot B γ) :
    P.IsShortRoot B k ∧ P.pairingIn ℤ γ k = 2 ∧
      P.root (P.reflectionPerm k γ) = P.root (b.highestShortRoot B) - P.root k ∧
      P.AreStronglyOrthogonal γ (P.reflectionPerm k γ) ∧
      P.IsLongRoot B (P.reflectionPerm k γ) := by
  obtain ⟨hratio, hlen⟩ := short_or_long_and_ratio_two b B hnotSL hnotG2
  set θ := b.highestShortRoot B
  have hθshort : P.IsShortRoot B θ := b.isShortRoot_highestShortRoot B
  have hkshort : P.IsShortRoot B k := (hratio k).resolve_right fun h ↦ by
    have h1R := congrArg (algebraMap S R) (hlen θ γ hθshort hγlong)
    have h2R := congrArg (algebraMap S R) (hlen θ k hθshort h)
    simp only [RootPositiveForm.algebraMap_rootLength, map_mul, map_ofNat] at h1R h2R
    have hform : B.form (P.root γ) (P.root γ) =
        B.form (P.root θ) (P.root θ) + 2 * B.form (P.root θ) (P.root k) +
          B.form (P.root k) (P.root k) := by rw [hγ]; exact form_add_self B _ _
    have h0 : B.form (P.root θ) (P.root θ) + 2 * B.form (P.root θ) (P.root k) = 0 := by
      linear_combination h1R - hform - h2R
    have hkθ : P.pairingIn S k θ = -1 := FaithfulSMul.algebraMap_injective S R <| by
      simp only [algebraMap_pairingIn, map_neg, map_one]
      have hpair := B.two_mul_apply_root_root k θ
      rw [show B.form (P.root k) (P.root θ) = B.form (P.root θ) (P.root k) from B.symm.eq _ _]
        at hpair
      exact mul_right_cancel₀ (B.form_apply_root_ne_zero θ) (by linear_combination -hpair + h0)
    have hcast : (P.pairingIn ℤ θ k : S) = P.pairingIn S θ k :=
      FaithfulSMul.algebraMap_injective S R <| by
        simp [← P.algebraMap_pairingIn ℤ]
    have hswap := B.pairingIn_mul_eq_pairingIn_mul_swap (S := S) k θ
    rw [hkθ, hlen θ k hθshort h, ← hcast] at hswap
    have hZ : (P.pairingIn ℤ θ k : S) * 2 = -1 :=
      mul_right_cancel₀ (B.rootLength_pos θ).ne' (by linear_combination hswap)
    have := Int.cast_injective (α := S) (by push_cast; linear_combination hZ :
      ((2 * P.pairingIn ℤ θ k : ℤ) : S) = ((-1 : ℤ) : S))
    omega
  have hθk0 : B.form (P.root θ) (P.root k) = 0 := by
    have hform : B.form (P.root γ) (P.root γ) =
        B.form (P.root θ) (P.root θ) + 2 * B.form (P.root θ) (P.root k) +
          B.form (P.root k) (P.root k) := by rw [hγ]; exact form_add_self B _ _
    have h1R := congrArg (algebraMap S R) (hlen k γ hkshort hγlong)
    have h2R := congrArg (algebraMap S R) (le_antisymm (hθshort k) (hkshort θ))
    simp only [RootPositiveForm.algebraMap_rootLength, map_mul, map_ofNat] at h1R h2R
    have h2form : (2 : R) * B.form (P.root θ) (P.root k) = 0 := by
      linear_combination -hform + h1R - h2R
    have hS : (2 : S) * B.posForm (P.rootSpanMem S θ) (P.rootSpanMem S k) = 0 :=
      FaithfulSMul.algebraMap_injective S R (by simpa [map_mul, map_ofNat] using h2form)
    simpa [← B.algebraMap_posForm] using
      congrArg (algebraMap S R) ((mul_eq_zero.mp hS).resolve_left two_ne_zero)
  have hpair : P.pairingIn ℤ γ k = 2 := by
    have h2form : 2 * B.form (P.root γ) (P.root k) = 2 * B.form (P.root k) (P.root k) := by
      rw [hγ, map_add, LinearMap.add_apply, hθk0, zero_add]
    have hR : P.pairing γ k = 2 := mul_right_cancel₀ (B.form_apply_root_ne_zero k)
      (by linear_combination -B.two_mul_apply_root_root γ k + h2form)
    exact Int.cast_injective (α := R) (by
      simp only [← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn ℤ]
      exact hR.trans (by simp))
  have hrefl : P.root (P.reflectionPerm k γ) = P.root θ - P.root k := by
    rw [root_reflectionPerm, reflection_apply, root_coroot'_eq_pairing,
      ← P.algebraMap_pairingIn ℤ, hpair, hγ]
    simp only [map_ofNat, two_smul]; abel
  refine ⟨hkshort, hpair, hrefl, ⟨?_, ?_, ?_, ?_⟩,
    (P.isLongRoot_reflectionPerm B k γ).mpr hγlong⟩
  · rintro ⟨m, hm⟩; exact P.two_smul_root_notMem_range θ ⟨m, by rw [hm, hγ, hrefl, two_smul]; abel⟩
  · rintro ⟨m, hm⟩; exact P.two_smul_root_notMem_range k ⟨m, by rw [hm, hγ, hrefl, two_smul]; abel⟩
  · intro heq; rw [hγ, hrefl] at heq
    exact P.two_smul_root_ne_zero k (by
      rw [two_smul, show P.root k + P.root k = (P.root θ + P.root k) - (P.root θ - P.root k) by
        abel, heq, sub_self])
  · intro heq; rw [hγ, hrefl] at heq
    exact P.two_smul_root_ne_zero θ (by
      rw [two_smul, show P.root θ + P.root θ = (P.root θ + P.root k) + (P.root θ - P.root k) by
        abel, heq, neg_add_cancel])

/-- **Full strongly orthogonal long-root decomposition (`prop:restricted-root-strong-orth-orbits`
(3))**: in any non-simply-laced non-`G₂` irreducible reduced crystallographic root pairing, every
short root `i` is half the sum of two strongly orthogonal long roots `γ₊, γ₋` whose difference is
`2 • α_δ` with `⟨γ₊, δ^∨⟩ = 2`. -/
theorem exists_areStronglyOrthogonal_longRoots_of_isShortRoot
    [IsStrictOrderedRing S] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (hnotSL : ∃ i₁ i₂ : ι, B.rootLength i₁ ≠ B.rootLength i₂)
    (hnotG2 : ∀ u v : ι, P.coxeterWeightIn ℤ u v ≠ 3) :
    (∃ k ∈ b.support, ∃ γ : ι, P.root γ = P.root (b.highestShortRoot B) + P.root k ∧
      P.IsLongRoot B γ) ∧
    (∀ i : ι, P.IsShortRoot B i → ∃ γ₁ γ₂ δ : ι,
      P.IsLongRoot B γ₁ ∧ P.IsLongRoot B γ₂ ∧ P.AreStronglyOrthogonal γ₁ γ₂ ∧
      P.root γ₁ + P.root γ₂ = (2 : R) • P.root i ∧
      P.root γ₁ - P.root γ₂ = (2 : R) • P.root δ ∧ P.pairingIn ℤ γ₁ δ = 2) := by
  obtain ⟨hratio, hlen⟩ := short_or_long_and_ratio_two b B hnotSL hnotG2
  let θ := b.highestShortRoot B
  have hex : ∃ k ∈ b.support, ∃ γ : ι, P.root γ = P.root θ + P.root k ∧ P.IsLongRoot B γ := by
    by_contra! H
    have heq : θ = b.highestRoot :=
      b.eq_highestRoot_of_forall_root_add_notMem (b.isPos_highestShortRoot B)
        fun k hk ⟨γ, hγ⟩ ↦ (hratio γ).elim
          (fun hγs ↦ by
            have hh := b.height_add hγ; rw [b.height_one_of_mem_support hk] at hh
            have hle : b.height γ ≤ b.height θ := b.height_le_height_highestShortRoot B hγs; omega)
          (H k hk γ hγ)
    have h2 := hlen θ b.highestRoot (b.isShortRoot_highestShortRoot B) (b.isLongRoot_highestRoot B)
    have hpos := B.rootLength_pos b.highestRoot; rw [heq] at h2; linarith
  refine ⟨hex, fun i hi ↦ ?_⟩
  obtain ⟨k, hk, γ, hγ, hγl⟩ := hex
  obtain ⟨-, hpair, hrefl, hso, hγ'l⟩ :=
    b.areStronglyOrthogonal_of_root_add_simple_isLongRoot B hnotSL hnotG2 hγ hγl
  obtain ⟨w, hw⟩ := b.exists_weylGroupToPerm_highestShortRoot_eq B hi
  let g : P.Aut := w
  refine ⟨P.weylGroupToPerm w γ, P.weylGroupToPerm w (P.reflectionPerm k γ), P.weylGroupToPerm w k,
    (P.isLongRoot_weylGroupToPerm B w γ).mpr hγl, (P.isLongRoot_weylGroupToPerm B w _).mpr hγ'l,
    hso.map g, ?_, ?_, (Hom.pairingIn_indexEquiv g.toHom ℤ γ k).trans hpair⟩
  · have hmap := congrArg (w • ·) (show P.root γ + P.root (P.reflectionPerm k γ) =
      (2 : R) • P.root θ by rw [hγ, hrefl, two_smul]; abel)
    rwa [smul_add, smul_comm w (2 : R), P.weylGroup_apply_root, P.weylGroup_apply_root,
      P.weylGroup_apply_root, hw] at hmap
  · have hmap := congrArg (w • ·) (show P.root γ - P.root (P.reflectionPerm k γ) =
      (2 : R) • P.root k by rw [hγ, hrefl, two_smul]; abel)
    rwa [smul_sub, smul_comm w (2 : R), P.weylGroup_apply_root, P.weylGroup_apply_root,
      P.weylGroup_apply_root] at hmap

end Nonempty

end HighestShortAndOrbits

/-! ### 2. Global Minimality of the Highest Coroot in the Coroot Lattice -/

section CorootLatticeMinimality

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [Nonempty ι]
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

omit [P.IsRootSystem] [P.IsReduced] [P.IsIrreducible] in
/-- The highest coroot `P.coroot b.highestRoot` is a nonzero dominant integral element of
`P.corootSpan ℤ`. -/
theorem isDominantIntegral_flip_coroot_highestRoot (b : P.Base) :
    P.coroot b.highestRoot ∈ P.corootSpan ℤ ∧ P.coroot b.highestRoot ≠ 0 ∧
      b.flip.IsDominantIntegral (P.coroot b.highestRoot) := by
  refine ⟨Submodule.subset_span ⟨b.highestRoot, rfl⟩, P.flip.ne_zero b.highestRoot,
    b.flip.isDominantIntegral_iff.mpr fun k hk ↦ ?_⟩
  have hnn := b.pairingIn_highestRoot_right_nonneg (b.isPos_of_mem_support (by simpa using hk))
  refine ⟨(P.pairingIn ℤ k b.highestRoot).toNat, ?_⟩
  change P.toLinearMap (P.root k) (P.coroot b.highestRoot) = _
  rw [P.root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ, algebraMap_int_eq,
    Int.coe_castRingHom, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]

omit [CharZero R] [IsDomain R] [Finite ι] [Nonempty ι] [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] in
private lemma eval_nat_of_posRootCone (b : P.Base) {q : N}
    (hq : b.flip.IsDominantIntegral q) {x : M} (hx : x ∈ TauCeti.posRootCone P b) :
    ∃ n : ℕ, P.toLinearMap x q = (n : R) := by
  classical
  obtain ⟨c, rfl⟩ := (TauCeti.mem_posRootCone P b).mp hx
  choose g hg using fun k : b.support ↦ b.flip.isDominantIntegral_iff.mp hq k.1 (by simp)
  refine ⟨∑ k : b.support, c k.1 * g k, ?_⟩
  rw [map_sum, LinearMap.sum_apply, ← Finset.sum_coe_sort b.support, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hgk : P.toLinearMap (P.root k.1) q = (g k : R) := hg k
  simp [hgk, nsmul_eq_mul]

omit [Nonempty ι] [P.IsRootSystem] [P.IsIrreducible] in
private lemma cone_eval_pos_flip (b : P.Base) {u : N}
    (hu : u ∈ TauCeti.posRootCone P.flip b.flip) (hu_ne : u ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ P.toLinearMap (TauCeti.twoWeylVector P b) u = (d : R) := by
  classical
  obtain ⟨c, rfl⟩ := (TauCeti.mem_posRootCone P.flip b.flip).mp hu
  obtain ⟨k, hk, hck⟩ : ∃ k ∈ b.support, 0 < c k := by
    by_contra! H
    exact hu_ne <| Finset.sum_eq_zero fun k hk ↦ by rw [Nat.le_zero.mp (H k hk), zero_smul]
  refine ⟨∑ k ∈ b.flip.support, 2 * c k, lt_of_lt_of_le (by omega : 0 < 2 * c k)
    (Finset.single_le_sum (f := fun k ↦ 2 * c k) (fun _ _ ↦ Nat.zero_le _) (by simpa using hk)),
    ?_⟩
  rw [map_sum, Nat.cast_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  change P.toLinearMap (TauCeti.twoWeylVector P b) (c k • P.coroot k) = _
  rw [map_nsmul, show P.toLinearMap (TauCeti.twoWeylVector P b) (P.coroot k) =
    P.coroot' k (TauCeti.twoWeylVector P b) from rfl,
    TauCeti.coroot'_twoWeylVector P b (by simpa using hk)]
  push_cast; ring

/-- **Global minimality of `Θ^∨` (`thm:restricted-root-primitivity-minimality` (4a))**: every
nonzero dominant element `p` of the coroot lattice `P.corootSpan ℤ` satisfies
`p - P.coroot b.highestRoot ∈ posRootCone P.flip b.flip`. -/
theorem sub_coroot_highestRoot_mem_posRootCone_flip (b : P.Base) {p : N}
    (hp_mem : p ∈ P.corootSpan ℤ) (hp_ne : p ≠ 0) (hp_dom : b.flip.IsDominantIntegral p) :
    p - P.coroot b.highestRoot ∈ TauCeti.posRootCone P.flip b.flip := by
  have : P.flip.IsReduced := P.flip_isReduced
  have height_two_rho {q : N} (hq : b.flip.IsDominantIntegral q) :
      ∃ m : ℕ, P.toLinearMap (TauCeti.twoWeylVector P b) q = (m : R) :=
    eval_nat_of_posRootCone b hq <| TauCeti.twoWeylVector_def P b ▸ sum_mem fun j hj ↦
      TauCeti.root_mem_posRootCone_of_mem_posRoots P b ((TauCeti.mem_posRootsFinset P b j).mp hj)
  suffices H : ∀ m : ℕ, ∀ q : N, q ∈ P.corootSpan ℤ → q ≠ 0 → b.flip.IsDominantIntegral q →
      P.toLinearMap (TauCeti.twoWeylVector P b) q = (m : R) →
      q - P.coroot b.highestRoot ∈ TauCeti.posRootCone P.flip b.flip from
    let ⟨m, hm⟩ := height_two_rho hp_dom; H m p hp_mem hp_ne hp_dom hm
  intro m; induction m using Nat.strong_induction_on with | _ m ih =>
  intro q hq_mem hq_ne hq_dom hqm
  set Θ := b.highestRoot
  obtain ⟨n, hn⟩ := eval_nat_of_posRootCone b hq_dom
    (TauCeti.root_mem_posRootCone_of_mem_posRoots P b
      ((TauCeti.mem_posRoots P b Θ).mpr b.isPos_highestRoot))
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    refine hq_ne (P.flip.eq_zero_of_mem_rootSpan_of_isMinusculeWeight hq_mem <|
      P.flip.isMinusculeWeight_iff.mpr fun j ↦ ?_)
    obtain ⟨a, ha⟩ := eval_nat_of_posRootCone b hq_dom (b.root_highestRoot_sub_mem_posRootCone j)
    let := P.indexNeg
    obtain ⟨a', ha'⟩ :=
      eval_nat_of_posRootCone b hq_dom (b.root_highestRoot_sub_mem_posRootCone (-j))
    have h1 : P.toLinearMap (P.root j) q = (n : R) - (a : R) := by
      rw [map_sub, LinearMap.sub_apply, hn] at ha; linear_combination -ha
    have h2 : P.toLinearMap (P.root j) q = (a' : R) - (n : R) := by
      rw [map_sub, LinearMap.sub_apply, hn, indexNeg_neg, root_reflectionPerm,
        reflection_apply_self, map_neg, LinearMap.neg_apply] at ha'; linear_combination ha'
    have := Int.cast_injective (α := R) (by push_cast; linear_combination -h1 + h2 :
      (((n : ℤ) - (a : ℤ) : ℤ) : R) = (((a' : ℤ) - (n : ℤ) : ℤ) : R))
    exact ⟨(n : ℤ) - (a : ℤ), by rw [abs_le]; omega, by
      change P.toLinearMap (P.root j) q = _; push_cast; exact h1⟩
  by_cases hy0 : q - P.coroot Θ = 0
  · rw [hy0]; exact zero_mem _
  · have hy_span : q - P.coroot Θ ∈ P.flip.rootSpan ℤ :=
      Submodule.sub_mem _ hq_mem (Submodule.subset_span ⟨Θ, rfl⟩)
    have hy_lat := P.flip.rootSpan_le_weightLattice hy_span
    obtain ⟨w, hw_dom⟩ := b.flip.exists_weylGroup_smul_isDominantIntegral hy_lat
    set q' : N := w • (q - P.coroot Θ)
    have hq'_ne : q' ≠ 0 := fun h0 ↦ hy0 ((MulAction.injective w) (h0.trans (smul_zero w).symm))
    have hq'_span : q' ∈ P.corootSpan ℤ := by
      have hadd := Submodule.add_mem _ (P.flip.weylGroup_smul_sub_mem_rootSpan w hy_lat) hy_span
      rwa [sub_add_cancel] at hadd
    have hq'_eq : q' = w • q - P.coroot (P.flip.weylGroupToPerm w Θ) := by
      change w • (q - P.flip.root Θ) = _; rw [smul_sub, P.flip.weylGroup_apply_root]; rfl
    have hcone_step : q - q' ∈ TauCeti.posRootCone P.flip b.flip ∧ q - q' ≠ 0 := by
      have step_aux (δ : ι) (u : P.flip.weylGroup) (hδ : δ ∈ TauCeti.posRoots P.flip b.flip)
          (hsplit : q - q' = P.coroot δ + (q - u • q)) :
          q - q' ∈ TauCeti.posRootCone P.flip b.flip ∧ q - q' ≠ 0 := by
        have hu := TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral
          (b.flip.isDominantIntegral_iff.mp hq_dom) u
        exact ⟨hsplit ▸ add_mem (TauCeti.root_mem_posRootCone_of_mem_posRoots P.flip b.flip hδ) hu,
          hsplit ▸ TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone P.flip b.flip hδ hu⟩
      rcases TauCeti.mem_posRoots_or_mem_negRoots P.flip b.flip (P.flip.weylGroupToPerm w Θ)
          with hwpos | hwneg
      · exact step_aux _ w hwpos (by rw [hq'_eq]; abel)
      · set γ := P.flip.reflectionPerm (P.flip.weylGroupToPerm w Θ) (P.flip.weylGroupToPerm w Θ)
        have hγ_pos : γ ∈ TauCeti.posRoots P.flip b.flip :=
          (TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots P.flip b.flip _).mpr hwneg
        have hcor_γ : P.coroot γ = -P.coroot (P.flip.weylGroupToPerm w Θ) := by
          change P.flip.root γ = -P.flip.root (P.flip.weylGroupToPerm w Θ)
          rw [P.flip.root_reflectionPerm, P.flip.reflection_apply_self]
        have hq'_γ : q' = w • q + P.coroot γ := by rw [hq'_eq, hcor_γ]; abel
        obtain ⟨a, ha⟩ := eval_nat_of_posRootCone b hw_dom
          (TauCeti.root_mem_posRootCone_of_mem_posRoots P b (by rwa [← TauCeti.posRoots_flip]))
        have hw_eval : P.flip.coroot' γ (w • q) = -(n : R) := by
          rw [P.flip.coroot'_reflectionPerm_self, LinearMap.neg_apply,
            P.flip.coroot'_weylGroupToPerm_smul]
          exact neg_inj.mp (by simpa using congrArg Neg.neg hn)
        have ha_eq : (a : R) = -(n : R) + 2 := by
          have h1 : P.flip.coroot' γ q' = (a : R) := ha
          rw [hq'_γ, map_add, hw_eval] at h1
          change -(n : R) + P.flip.coroot' γ (P.flip.root γ) = (a : R) at h1
          rw [P.flip.root_coroot'_eq_pairing, P.flip.pairing_same] at h1; exact h1.symm
        have := Int.cast_injective (α := R) (by push_cast; exact ha_eq :
          ((a : ℤ) : R) = ((-(n : ℤ) + 2 : ℤ) : R))
        have hn_two : n = 2 := by omega
        let v : P.flip.weylGroup := weylGroup.ofIdx P.flip γ * w
        have hv_q : v • q = q' + P.coroot γ := by
          rw [show v • q = P.flip.reflection γ (w • q) by simp [v, mul_smul],
            P.flip.reflection_apply, show P.flip.coroot' γ (w • q) = -(2 : R) by
              simpa [hn_two] using hw_eval]
          change w • q - -(2 : R) • P.coroot γ = q' + P.coroot γ
          rw [hq'_γ, neg_smul, sub_neg_eq_add, two_smul]; abel
        exact step_aux γ v hγ_pos (by rw [hv_q]; abel)
    obtain ⟨m', hm'⟩ := height_two_rho hw_dom
    obtain ⟨d, hd_pos, hd⟩ := cone_eval_pos_flip b hcone_step.1 hcone_step.2
    have hm_lt : m' < m := by
      have := Nat.cast_injective (R := R) (by
        rw [Nat.cast_add, ← hm', ← hd, ← map_add, show q' + (q - q') = q by abel, hqm] :
          ((m' + d : ℕ) : R) = (m : R))
      omega
    simpa only [sub_add_sub_cancel] using
      add_mem hcone_step.1 (ih m' hm_lt q' hq'_span hq'_ne hw_dom hm')

/-- `P.coroot b.highestRoot` is the unique minimal nonzero dominant element of `P.corootSpan ℤ`. -/
theorem eq_coroot_highestRoot_iff_minimal_dominant_mem_corootSpan (b : P.Base) (p : N) :
    p = P.coroot b.highestRoot ↔
      p ∈ P.corootSpan ℤ ∧ p ≠ 0 ∧ b.flip.IsDominantIntegral p ∧
      ∀ q ∈ P.corootSpan ℤ, q ≠ 0 → b.flip.IsDominantIntegral q →
        q - p ∈ TauCeti.posRootCone P.flip b.flip := by
  obtain ⟨hmem, hne, hdom⟩ := b.isDominantIntegral_flip_coroot_highestRoot
  refine ⟨fun h ↦ h ▸ ⟨hmem, hne, hdom, fun q hqm hqn hqd ↦
    b.sub_coroot_highestRoot_mem_posRootCone_flip hqm hqn hqd⟩, fun ⟨hpm, hpn, hpd, hmin⟩ ↦ ?_⟩
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone P.flip b.flip
    (b.sub_coroot_highestRoot_mem_posRootCone_flip hpm hpn hpd)
    (hmin (P.coroot b.highestRoot) hmem hne hdom) (by abel))

omit [P.IsRootSystem] [P.IsIrreducible] in
/-- Sharpness witness for `hp_ne` in `sub_coroot_highestRoot_mem_posRootCone_flip`: `0` lies in
`P.corootSpan ℤ` and is `b.flip`-dominant, yet `0 - P.coroot b.highestRoot` does not lie in
`TauCeti.posRootCone P.flip b.flip`. -/
theorem zero_sub_coroot_highestRoot_notMem_posRootCone_flip (b : P.Base) :
    (0 : N) ∈ P.corootSpan ℤ ∧ b.flip.IsDominantIntegral (0 : N) ∧
      (0 : N) - P.coroot b.highestRoot ∉ TauCeti.posRootCone P.flip b.flip := by
  obtain ⟨_, hne, hdom⟩ := b.isDominantIntegral_flip_coroot_highestRoot
  refine ⟨zero_mem _, b.flip.isDominantIntegral_zero, fun hmem ↦ ?_⟩
  have hneg_mem : -P.coroot b.highestRoot ∈ TauCeti.posRootCone P.flip b.flip := by
    simpa only [zero_sub] using hmem
  obtain ⟨d, hd_pos, hd⟩ := cone_eval_pos_flip b hneg_mem (neg_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := eval_nat_of_posRootCone b hdom <|
    TauCeti.twoWeylVector_def P b ▸ sum_mem fun j hj ↦
      TauCeti.root_mem_posRootCone_of_mem_posRoots P b ((TauCeti.mem_posRootsFinset P b j).mp hj)
  have hzero : ((d + m : ℕ) : R) = ((0 : ℕ) : R) := by
    rw [Nat.cast_add, ← hd, ← hm, ← map_add, neg_add_cancel, map_zero, Nat.cast_zero]
  have hsum : d + m = 0 := Nat.cast_injective (R := R) hzero
  omega

end CorootLatticeMinimality
end Base

instance instNonemptyIndivisibleRoots {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (Q : RootPairing ι R M N) [Finite ι] [Nonempty ι] [Q.IsCrystallographic] :
    Nonempty Q.indivisibleRoots := by
  obtain ⟨i⟩ := ‹Nonempty ι›; by_cases hi : Q.IsIndivisibleRoot i
  · exact ⟨⟨i, Q.mem_indivisibleRoots.mpr hi⟩⟩
  · obtain ⟨j, hj⟩ := Q.isDivisibleRoot_iff.mp (Q.not_isIndivisibleRoot_iff.mp hi)
    exact ⟨⟨j, Q.mem_indivisibleRoots.mpr <| Q.isIndivisibleRoot_iff.mpr fun k hk ↦
      Q.four_smul_root_notMem_range k ⟨i, by rw [hj, hk, ← mul_smul]; norm_num⟩⟩⟩

instance instNonemptyUnmultipliableRoots {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (Q : RootPairing ι R M N) [Finite ι] [Nonempty ι] [Q.IsCrystallographic] :
    Nonempty Q.unmultipliableRoots := by
  obtain ⟨i⟩ := ‹Nonempty ι›; by_cases hi : Q.IsUnmultipliableRoot i
  · exact ⟨⟨i, Q.mem_unmultipliableRoots.mpr hi⟩⟩
  · obtain ⟨j, hj⟩ := Q.isMultipliableRoot_iff.mp (Q.not_isUnmultipliableRoot_iff.mp hi)
    exact ⟨⟨j, Q.mem_unmultipliableRoots.mpr <| Q.isUnmultipliableRoot_iff.mpr fun k hk ↦
      Q.four_smul_root_notMem_range i ⟨k, by rw [hk, hj, ← mul_smul]; norm_num⟩⟩⟩

/-- **Global minimality of `Θ_Q^∨` (`thm:restricted-root-primitivity-minimality` (4b))**: given a
finite crystallographic root system `Q` over a field `K` of characteristic zero whose unmultipliable
subsystem is irreducible, together with bases `b_ind` of `Q.indivisiblePairing` and `b_unm` of
`Q.unmultipliablePairing` such that every `u ∈ b_unm.support` is `1` or `2` times an element of
`b_ind.support`, the highest coroot `Q.coroot b_unm.highestRoot.1` is the unique smallest nonzero
element of `Q.corootSpan ℤ` pairing nonnegatively with `b_ind`. -/
theorem sub_coroot_highestRoot_unmultipliable_mem_posRootCone
    {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (Q : RootPairing ι K M N) [Finite ι] [Nonempty ι]
    [Q.IsRootSystem] [Q.IsCrystallographic] [Q.unmultipliablePairing.IsIrreducible]
    (b_ind : Q.indivisiblePairing.Base) (b_unm : Q.unmultipliablePairing.Base)
    (hbase_rel : ∀ u ∈ b_unm.support, ∃ s ∈ b_ind.support,
      Q.root u.1 = Q.root s.1 ∨ Q.root u.1 = (2 : K) • Q.root s.1)
    {p : N} (hp_mem : p ∈ Q.corootSpan ℤ) (hp_ne : p ≠ 0)
    (hp_dom : ∀ s ∈ b_ind.support, ∃ n : ℕ, Q.toLinearMap (Q.root s.1) p = (n : K)) :
    p - Q.coroot b_unm.highestRoot.1 ∈
      TauCeti.posRootCone Q.unmultipliablePairing.flip b_unm.flip := by
  have hp_mem_unm : p ∈ Q.unmultipliablePairing.corootSpan ℤ := by
    rw [show Q.unmultipliablePairing.corootSpan ℤ = span ℤ (Q.coroot '' Q.unmultipliableRoots) by
        change span ℤ (range Q.unmultipliablePairing.coroot) = _
        rw [show range Q.unmultipliablePairing.coroot = Q.coroot '' Q.unmultipliableRoots by
          ext; simp], Q.span_int_coroot_unmultipliableRoots]
    exact hp_mem
  have hp_dom_unm : b_unm.flip.IsDominantIntegral p :=
    b_unm.flip.isDominantIntegral_iff.mpr fun u hu ↦ by
      obtain ⟨s, hs, hrel⟩ := hbase_rel u (by simpa using hu)
      obtain ⟨n, hn⟩ := hp_dom s hs
      have hcor : Q.unmultipliablePairing.flip.coroot' u p = Q.toLinearMap (Q.root u.1) p := by
        change Q.unmultipliablePairing.toLinearMap (Q.unmultipliablePairing.root u) p = _
        rw [Q.unmultipliablePairing_toLinearMap, Q.unmultipliablePairing_root]
      rcases hrel with h1 | h2
      · exact ⟨n, by rw [hcor, h1, hn]⟩
      · exact ⟨2 * n, by
          rw [hcor, h2, map_smul, LinearMap.smul_apply, hn, smul_eq_mul, Nat.cast_mul,
            Nat.cast_ofNat]⟩
  simpa only [Q.unmultipliablePairing_coroot] using
    RootPairing.Base.sub_coroot_highestRoot_mem_posRootCone_flip b_unm
      hp_mem_unm hp_ne hp_dom_unm

/-- Uniqueness characterization of `Q.coroot b_unm.highestRoot.1` as the minimal nonzero
`b_ind`-dominant element of `Q.corootSpan ℤ`. -/
theorem eq_coroot_highestRoot_unmultipliable_iff_minimal_dominant
    {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (Q : RootPairing ι K M N) [Finite ι] [Nonempty ι]
    [Q.IsRootSystem] [Q.IsCrystallographic] [Q.unmultipliablePairing.IsIrreducible]
    (b_ind : Q.indivisiblePairing.Base) (b_unm : Q.unmultipliablePairing.Base)
    (hbase_rel : ∀ u ∈ b_unm.support, ∃ s ∈ b_ind.support,
      Q.root u.1 = Q.root s.1 ∨ Q.root u.1 = (2 : K) • Q.root s.1) (p : N) :
    p = Q.coroot b_unm.highestRoot.1 ↔
      p ∈ Q.corootSpan ℤ ∧ p ≠ 0 ∧
      (∀ s ∈ b_ind.support, ∃ n : ℕ, Q.toLinearMap (Q.root s.1) p = (n : K)) ∧
      ∀ q ∈ Q.corootSpan ℤ, q ≠ 0 →
        (∀ s ∈ b_ind.support, ∃ n : ℕ, Q.toLinearMap (Q.root s.1) q = (n : K)) →
        q - p ∈ TauCeti.posRootCone Q.unmultipliablePairing.flip b_unm.flip := by
  have isPos_unm (w : Q.unmultipliableRoots)
      (hw_pos : Q.root w.1 ∈ TauCeti.posRootCone Q.indivisiblePairing b_ind) :
      b_unm.IsPos w := by
    let := Q.unmultipliablePairing.indexNeg
    by_contra hw_neg
    have hnw := (Base.IsPos.or_neg b_unm w).resolve_left hw_neg
    obtain ⟨c, hc⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots Q.unmultipliablePairing b_unm
      ((TauCeti.mem_posRoots Q.unmultipliablePairing b_unm (-w)).mpr hnw)
    have hunm_cone : ∀ v ∈ b_unm.support,
        Q.unmultipliablePairing.root v ∈ TauCeti.posRootCone Q.indivisiblePairing b_ind :=
      fun v hv ↦ by
        rw [Q.unmultipliablePairing_root]
        obtain ⟨s', hs', h1 | h2⟩ := hbase_rel v hv
        · have hs_cone := TauCeti.root_mem_posRootCone_of_mem_posRoots Q.indivisiblePairing b_ind
            ((TauCeti.mem_posRoots Q.indivisiblePairing b_ind s').mpr
              (b_ind.isPos_of_mem_support hs'))
          rw [Q.indivisiblePairing_root] at hs_cone; rwa [h1]
        · have hs_cone := TauCeti.root_mem_posRootCone_of_mem_posRoots Q.indivisiblePairing b_ind
            ((TauCeti.mem_posRoots Q.indivisiblePairing b_ind s').mpr
              (b_ind.isPos_of_mem_support hs'))
          rw [Q.indivisiblePairing_root] at hs_cone
          rw [h2, two_smul K]; exact add_mem hs_cone hs_cone
    have hneg_cone : -Q.root w.1 ∈ TauCeti.posRootCone Q.indivisiblePairing b_ind := by
      have hroot : Q.unmultipliablePairing.root (-w) = -Q.root w.1 := by
        rw [Q.unmultipliablePairing.root_neg_index, Q.unmultipliablePairing_root]
      rw [← hroot, hc.2]
      exact sum_mem fun v hv ↦ nsmul_mem (hunm_cone v hv) (c v)
    exact Q.ne_zero w.1
      (TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone Q.indivisiblePairing b_ind
        hw_pos hneg_cone (add_neg_cancel _))
  have hΘ_mem : Q.coroot b_unm.highestRoot.1 ∈ Q.corootSpan ℤ :=
    Submodule.subset_span ⟨b_unm.highestRoot.1, rfl⟩
  have hΘ_ne : Q.coroot b_unm.highestRoot.1 ≠ 0 := Q.flip.ne_zero b_unm.highestRoot.1
  have hΘ_dom : ∀ s ∈ b_ind.support, ∃ n : ℕ,
      Q.toLinearMap (Q.root s.1) (Q.coroot b_unm.highestRoot.1) = (n : K) := by
    intro s hs
    have hs_pos : Q.root s.1 ∈ TauCeti.posRootCone Q.indivisiblePairing b_ind := by
      simpa only [Q.indivisiblePairing_root] using
        TauCeti.root_mem_posRootCone_of_mem_posRoots Q.indivisiblePairing b_ind
          ((TauCeti.mem_posRoots Q.indivisiblePairing b_ind s).mpr (b_ind.isPos_of_mem_support hs))
    obtain ⟨z, hz⟩ : ∃ z : ℤ,
        Q.toLinearMap (Q.root s.1) (Q.coroot b_unm.highestRoot.1) = (z : K) := by
      rw [Q.root_coroot_eq_pairing, ← Q.algebraMap_pairingIn ℤ, algebraMap_int_eq,
        Int.coe_castRingHom]
      exact ⟨Q.pairingIn ℤ s.1 b_unm.highestRoot.1, rfl⟩
    refine ⟨z.toNat, ?_⟩
    rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg ?_]
    by_cases hsu : Q.IsUnmultipliableRoot s.1
    · let su : Q.unmultipliableRoots := ⟨s.1, Q.mem_unmultipliableRoots.mpr hsu⟩
      have hnn := b_unm.pairingIn_highestRoot_right_nonneg (isPos_unm su hs_pos)
      have heq : (Q.unmultipliablePairing.pairingIn ℤ su b_unm.highestRoot : K) = (z : K) := by
        rw [← hz, ← Q.unmultipliablePairing_root su,
          ← Q.unmultipliablePairing_coroot b_unm.highestRoot,
          ← Q.unmultipliablePairing_toLinearMap, Q.unmultipliablePairing.root_coroot_eq_pairing,
          ← Q.unmultipliablePairing.algebraMap_pairingIn ℤ, algebraMap_int_eq, Int.coe_castRingHom]
      exact (Int.cast_injective (α := K) heq) ▸ hnn
    · obtain ⟨u, hu⟩ := Q.isMultipliableRoot_iff.mp (Q.not_isUnmultipliableRoot_iff.mp hsu)
      have hu_unm : Q.IsUnmultipliableRoot u := Q.isUnmultipliableRoot_of_root_eq_two_smul hu
      let uu : Q.unmultipliableRoots := ⟨u, Q.mem_unmultipliableRoots.mpr hu_unm⟩
      have hnn := b_unm.pairingIn_highestRoot_right_nonneg
        (isPos_unm uu (by rw [hu, two_smul K]; exact add_mem hs_pos hs_pos))
      have h2z : (Q.unmultipliablePairing.pairingIn ℤ uu b_unm.highestRoot : K) =
          ((2 * z : ℤ) : K) := by
        have h1 := congrArg (fun x ↦ Q.toLinearMap x (Q.coroot b_unm.highestRoot.1)) hu
        rw [← Q.unmultipliablePairing_root uu, map_smul, LinearMap.smul_apply, smul_eq_mul, hz]
          at h1
        rw [← Q.unmultipliablePairing_coroot b_unm.highestRoot,
          ← Q.unmultipliablePairing_toLinearMap, Q.unmultipliablePairing.root_coroot_eq_pairing,
          ← Q.unmultipliablePairing.algebraMap_pairingIn ℤ, algebraMap_int_eq, Int.coe_castRingHom]
          at h1
        push_cast; exact h1
      have := Int.cast_injective (α := K) h2z
      omega
  refine ⟨fun h ↦ h ▸ ⟨hΘ_mem, hΘ_ne, hΘ_dom, fun q hqm hqn hqd ↦
    sub_coroot_highestRoot_unmultipliable_mem_posRootCone Q b_ind b_unm hbase_rel hqm hqn hqd⟩,
    fun ⟨hpm, hpn, hpd, hmin⟩ ↦ ?_⟩
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone
    Q.unmultipliablePairing.flip b_unm.flip
    (sub_coroot_highestRoot_unmultipliable_mem_posRootCone Q b_ind b_unm hbase_rel hpm hpn hpd)
    (hmin (Q.coroot b_unm.highestRoot.1) hΘ_mem hΘ_ne hΘ_dom) (by abel))

/-! ### 3. Root Involutions, Restricted Weights/Roots, and Restricted Coroots -/

section InvolutionObjects

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- The **negation automorphism** `-id_P ∈ P.Aut`, acting as `-1` on `(M, N)` and `i ↦ sᵢ(i)`. -/
def negAut : P.Aut where
  weightMap := -LinearMap.id
  coweightMap := -LinearMap.id
  indexEquiv :=
    { toFun i := P.reflectionPerm i i
      invFun i := P.reflectionPerm i i
      left_inv i := by dsimp only; exact P.root.injective (by simp)
      right_inv i := by dsimp only; exact P.root.injective (by simp) }
  weight_coweight_transpose := by ext φ x; simp
  root_weightMap := by ext i; simp [root_reflectionPerm]
  coroot_coweightMap := by ext i; simp [coroot_reflectionPerm]
  bijective_weightMap := Involutive.bijective neg_involutive
  bijective_coweightMap := Involutive.bijective neg_involutive

lemma negAut_weightEquiv_apply (x : M) : P.negAut.weightEquiv x = -x := by
  change (-LinearMap.id : M →ₗ[R] M) x = -x; simp

lemma negAut_coweightEquiv_apply (y : N) : P.negAut.coweightEquiv y = -y := by
  change (-LinearMap.id : N →ₗ[R] N) y = -y; simp

@[simp] lemma negAut_indexEquiv_apply (i : ι) :
    P.negAut.indexEquiv i = P.reflectionPerm i i := (rfl)

@[simp] lemma negAut_sq : P.negAut ^ 2 = 1 := by
  refine Equiv.weightHom_injective P <| LinearEquiv.ext fun x ↦ ?_
  change P.negAut.weightEquiv (P.negAut.weightEquiv x) = x
  rw [negAut_weightEquiv_apply, negAut_weightEquiv_apply, neg_neg]

/-- `P.negAut` is central in `P.Aut`. -/
theorem commute_negAut (g : P.Aut) : Commute P.negAut g := by
  refine Equiv.weightHom_injective P <| LinearEquiv.ext fun x ↦ ?_
  change P.negAut.weightEquiv (g.weightEquiv x) = g.weightEquiv (P.negAut.weightEquiv x)
  rw [negAut_weightEquiv_apply, negAut_weightEquiv_apply, map_neg]

/-- `σ ∈ P.Aut` is a **root involution** when `σ ^ 2 = 1`. -/
def IsRootInvolution (σ : P.Aut) : Prop := σ ^ 2 = 1

lemma isRootInvolution_def (σ : P.Aut) : P.IsRootInvolution σ ↔ σ ^ 2 = 1 := (Iff.rfl)

@[simp] lemma isRootInvolution_iff {σ : P.Aut} : P.IsRootInvolution σ ↔ σ ^ 2 = 1 := (Iff.rfl)

lemma IsRootInvolution.inv_eq {P : RootPairing ι R M N} {σ : P.Aut} (h : P.IsRootInvolution σ) :
    σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (sq σ ▸ h)

lemma IsRootInvolution.indexEquiv_apply_self {P : RootPairing ι R M N} {σ : P.Aut}
    (h : P.IsRootInvolution σ) (i : ι) : σ.indexEquiv (σ.indexEquiv i) = i := by
  change (σ * σ).indexEquiv i = i; rw [← sq, h]; rfl

lemma IsRootInvolution.weightEquiv_apply_self {P : RootPairing ι R M N} {σ : P.Aut}
    (h : P.IsRootInvolution σ) (x : M) : σ.weightEquiv (σ.weightEquiv x) = x := by
  change (σ * σ).weightEquiv x = x; rw [← sq, h]; rfl

lemma IsRootInvolution.coweightEquiv_apply_self {P : RootPairing ι R M N} {σ : P.Aut}
    (h : P.IsRootInvolution σ) (y : N) : σ.coweightEquiv (σ.coweightEquiv y) = y := by
  change (σ * σ).coweightEquiv y = y; rw [← sq, h]; rfl

lemma IsRootInvolution.coweightEquiv_coroot {P : RootPairing ι R M N} {σ : P.Aut}
    (h : P.IsRootInvolution σ) (i : ι) :
    σ.coweightEquiv (P.coroot i) = P.coroot (σ.indexEquiv i) := by
  have hc := Hom.coroot_coweightMap_apply P P i σ.toHom
  rw [(Equiv.symm_apply_eq σ.indexEquiv).mpr (h.indexEquiv_apply_self i).symm] at hc; exact hc

/-- A root involution `σ` is **normal** when `αᵢ + α_{σ(i)} ∉ range P.root` for every `i : ι`. -/
def IsNormalInvolution (σ : P.Aut) : Prop :=
  P.IsRootInvolution σ ∧ ∀ i : ι, P.root i + P.root (σ.indexEquiv i) ∉ range P.root

lemma isNormalInvolution_def (σ : P.Aut) :
    P.IsNormalInvolution σ ↔
      P.IsRootInvolution σ ∧ ∀ i : ι, P.root i + P.root (σ.indexEquiv i) ∉ range P.root := (Iff.rfl)

/-- Root indices fixed by `σ`: `I^σ = {i | σ(i) = i}`. -/
def fixedRoots (σ : P.Aut) : Set ι := {i | σ.indexEquiv i = i}

lemma fixedRoots_def (σ : P.Aut) : P.fixedRoots σ = {i | σ.indexEquiv i = i} := (rfl)

@[simp] lemma mem_fixedRoots {σ : P.Aut} {i : ι} : i ∈ P.fixedRoots σ ↔ σ.indexEquiv i = i :=
  (Iff.rfl)

/-- Root indices moved by `σ`: `I \ I^σ = {i | σ(i) ≠ i}`. -/
def nonFixedRoots (σ : P.Aut) : Set ι := {i | σ.indexEquiv i ≠ i}

lemma nonFixedRoots_def (σ : P.Aut) : P.nonFixedRoots σ = {i | σ.indexEquiv i ≠ i} := (rfl)

@[simp] lemma mem_nonFixedRoots {σ : P.Aut} {i : ι} : i ∈ P.nonFixedRoots σ ↔ σ.indexEquiv i ≠ i :=
  (Iff.rfl)

lemma fixedRoots_union_nonFixedRoots (σ : P.Aut) :
    P.fixedRoots σ ∪ P.nonFixedRoots σ = univ := by
  ext i; simp [em]

lemma disjoint_fixedRoots_nonFixedRoots (σ : P.Aut) :
    Disjoint (P.fixedRoots σ) (P.nonFixedRoots σ) :=
  Set.disjoint_left.mpr fun _ hi hni ↦ hni hi

/-- Anti-fixed weight submodule `M^{-σ} = {x ∈ M | σ(x) = -x}`. -/
def antiFixedWeightSubmodule (σ : P.Aut) : Submodule R M :=
  LinearMap.ker (LinearMap.id + σ.weightEquiv.toLinearMap)

@[simp] lemma mem_antiFixedWeightSubmodule {σ : P.Aut} {x : M} :
    x ∈ P.antiFixedWeightSubmodule σ ↔ σ.weightEquiv x = -x := by
  simp only [antiFixedWeightSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, add_comm x, add_eq_zero_iff_eq_neg]

/-- Anti-fixed coweight submodule `N^{-σ} = {y ∈ N | σ^∨(y) = -y}`. -/
def antiFixedCoweightSubmodule (σ : P.Aut) : Submodule R N :=
  LinearMap.ker (LinearMap.id + σ.coweightEquiv.toLinearMap)

@[simp] lemma mem_antiFixedCoweightSubmodule {σ : P.Aut} {y : N} :
    y ∈ P.antiFixedCoweightSubmodule σ ↔ σ.coweightEquiv y = -y := by
  simp only [antiFixedCoweightSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, add_comm y, add_eq_zero_iff_eq_neg]

/-- Restricted weight map `x ↦ x - σ(x)`. -/
def restrictedWeightMap (σ : P.Aut) : M →ₗ[R] M := LinearMap.id - σ.weightEquiv.toLinearMap

@[simp] lemma restrictedWeightMap_apply (σ : P.Aut) (x : M) :
    P.restrictedWeightMap σ x = x - σ.weightEquiv x := (rfl)

/-- Half-projection `x ↦ (1/2)(x - σ(x))` onto `M^{-σ}` when `2` is invertible in `R`. -/
def halfRestrictedWeightMap [Invertible (2 : R)] (σ : P.Aut) : M →ₗ[R] M :=
  ⅟(2 : R) • P.restrictedWeightMap σ

lemma halfRestrictedWeightMap_def [Invertible (2 : R)] (σ : P.Aut) :
    P.halfRestrictedWeightMap σ = ⅟(2 : R) • P.restrictedWeightMap σ := (rfl)

@[simp] lemma two_smul_halfRestrictedWeightMap [Invertible (2 : R)] (σ : P.Aut) (x : M) :
    (2 : R) • P.halfRestrictedWeightMap σ x = P.restrictedWeightMap σ x := by
  simp [halfRestrictedWeightMap, smul_smul]

/-- The **restricted root** `ᾱᵢ = αᵢ - α_{σ(i)}`. -/
def restrictedRoot (σ : P.Aut) (i : ι) : M := P.root i - P.root (σ.indexEquiv i)

lemma restrictedRoot_def (σ : P.Aut) (i : ι) :
    P.restrictedRoot σ i = P.root i - P.root (σ.indexEquiv i) := (rfl)

/-- Half-projected restricted root `(1/2)(αᵢ - α_{σ(i)})` when `2` is invertible in `R`. -/
def halfRestrictedRoot [Invertible (2 : R)] (σ : P.Aut) (i : ι) : M :=
  ⅟(2 : R) • P.restrictedRoot σ i

lemma halfRestrictedRoot_def [Invertible (2 : R)] (σ : P.Aut) (i : ι) :
    P.halfRestrictedRoot σ i = ⅟(2 : R) • P.restrictedRoot σ i := (rfl)

@[simp] lemma two_smul_halfRestrictedRoot [Invertible (2 : R)] (σ : P.Aut) (i : ι) :
    (2 : R) • P.halfRestrictedRoot σ i = P.restrictedRoot σ i := by
  simp [halfRestrictedRoot, smul_smul]

/-- The **restricted root set** `Φ̄ = {ᾱᵢ | i ∈ I \ I^σ}`. -/
def restrictedRootSet (σ : P.Aut) : Set M := P.restrictedRoot σ '' P.nonFixedRoots σ

lemma restrictedRootSet_def (σ : P.Aut) :
    P.restrictedRootSet σ = P.restrictedRoot σ '' P.nonFixedRoots σ := (rfl)

lemma restrictedRoot_eq_restrictedWeightMap (σ : P.Aut) (i : ι) :
    P.restrictedRoot σ i = P.restrictedWeightMap σ (P.root i) := by
  simp [restrictedRoot, Hom.root_weightMap_apply]

lemma restrictedRoot_mem_antiFixedWeightSubmodule {P : RootPairing ι R M N} {σ : P.Aut}
    (hσ : P.IsRootInvolution σ) (i : ι) :
    P.restrictedRoot σ i ∈ P.antiFixedWeightSubmodule σ := by
  rw [mem_antiFixedWeightSubmodule, restrictedRoot, map_sub, Equiv.weightEquiv_apply,
    Equiv.weightEquiv_apply, Hom.root_weightMap_apply, Hom.root_weightMap_apply,
    hσ.indexEquiv_apply_self, neg_sub]

lemma halfRestrictedRoot_mem_antiFixedWeightSubmodule [Invertible (2 : R)]
    {P : RootPairing ι R M N} {σ : P.Aut} (hσ : P.IsRootInvolution σ) (i : ι) :
    P.halfRestrictedRoot σ i ∈ P.antiFixedWeightSubmodule σ :=
  Submodule.smul_mem _ _ (P.restrictedRoot_mem_antiFixedWeightSubmodule hσ i)

@[simp] lemma restrictedRoot_eq_zero_iff (σ : P.Aut) (i : ι) :
    P.restrictedRoot σ i = 0 ↔ i ∈ P.fixedRoots σ := by
  rw [restrictedRoot, sub_eq_zero, P.root.injective.eq_iff, mem_fixedRoots, eq_comm]

lemma restrictedRoot_negAut_apply (σ : P.Aut) (i : ι) :
    P.restrictedRoot σ (P.negAut.indexEquiv i) = -P.restrictedRoot σ i := by
  have hcomm : σ.indexEquiv (P.negAut.indexEquiv i) = P.negAut.indexEquiv (σ.indexEquiv i) := by
    change (σ * P.negAut).indexEquiv i = (P.negAut * σ).indexEquiv i
    rw [(P.commute_negAut σ).eq]
  rw [restrictedRoot, restrictedRoot, hcomm, negAut_indexEquiv_apply, negAut_indexEquiv_apply,
    root_reflectionPerm, reflection_apply_self, root_reflectionPerm, reflection_apply_self]
  abel

lemma neg_mem_restrictedRootSet_iff {P : RootPairing ι R M N} (σ : P.Aut) {x : M} :
    -x ∈ P.restrictedRootSet σ ↔ x ∈ P.restrictedRootSet σ := by
  have aux : ∀ y ∈ P.restrictedRootSet σ, -y ∈ P.restrictedRootSet σ := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨P.negAut.indexEquiv i, fun hfix ↦ hi ?_, P.restrictedRoot_negAut_apply σ i⟩
    have hcomm : σ.indexEquiv (P.negAut.indexEquiv i) = P.negAut.indexEquiv (σ.indexEquiv i) := by
      change (σ * P.negAut).indexEquiv i = (P.negAut * σ).indexEquiv i
      rw [(P.commute_negAut σ).eq]
    rw [hcomm] at hfix; exact P.negAut.indexEquiv.injective hfix
  exact ⟨fun h ↦ by simpa using aux (-x) h, aux x⟩

end InvolutionObjects

section InvolutionCoroots

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N)

/-- The **restricted coroot** `ᾱᵢ^∨ = (2 - ⟨αᵢ, α_{σ(i)}^∨⟩)⁻¹ • (αᵢ^∨ - α_{σ(i)}^∨)`. -/
def restrictedCoroot (σ : P.Aut) (i : ι) : N :=
  (2 - P.pairing i (σ.indexEquiv i))⁻¹ • (P.coroot i - P.coroot (σ.indexEquiv i))

lemma restrictedCoroot_def (σ : P.Aut) (i : ι) :
    P.restrictedCoroot σ i =
      (2 - P.pairing i (σ.indexEquiv i))⁻¹ • (P.coroot i - P.coroot (σ.indexEquiv i)) := (rfl)

/-- The **unmultipliable restricted coroot** `α̂ᵢ^∨`: `(1/2) ᾱᵢ^∨` when `⟨αᵢ, α_{σ(i)}^∨⟩ = 1`
and `ᾱᵢ^∨` otherwise. -/
def unmultipliableRestrictedCoroot [P.IsCrystallographic] (σ : P.Aut) (i : ι) : N :=
  if P.pairingIn ℤ i (σ.indexEquiv i) = 1 then (2 : K)⁻¹ • P.restrictedCoroot σ i
  else P.restrictedCoroot σ i

lemma unmultipliableRestrictedCoroot_def [P.IsCrystallographic] (σ : P.Aut) (i : ι) :
    P.unmultipliableRestrictedCoroot σ i =
      if P.pairingIn ℤ i (σ.indexEquiv i) = 1 then (2 : K)⁻¹ • P.restrictedCoroot σ i
      else P.restrictedCoroot σ i := (rfl)

@[simp] lemma restrictedCoroot_of_mem_fixedRoots {P : RootPairing ι K M N} {σ : P.Aut} {i : ι}
    (hi : i ∈ P.fixedRoots σ) : P.restrictedCoroot σ i = 0 := by
  have hfix : σ.indexEquiv i = i := hi
  rw [restrictedCoroot, hfix, sub_self, smul_zero]

lemma restrictedCoroot_of_root_neg [Finite ι] [HasUniqueDiv M] [HasUniqueDiv N]
    {P : RootPairing ι K M N} {σ : P.Aut} {i : ι} (hneg : P.root (σ.indexEquiv i) = -P.root i) :
    P.restrictedCoroot σ i = (2 : K)⁻¹ • P.coroot i := by
  have hc : P.coroot (σ.indexEquiv i) = -P.coroot i := by
    simpa using (P.coroot_eq_smul_coroot_iff.mpr
      (show P.root i = (-1 : K) • P.root (σ.indexEquiv i) by rw [hneg, neg_one_smul, neg_neg]))
  have hp : P.pairing i (σ.indexEquiv i) = -2 := by
    rw [← P.root_coroot_eq_pairing, hc, map_neg, P.root_coroot_eq_pairing, P.pairing_same]
  rw [restrictedCoroot, hp, hc]
  simp only [sub_neg_eq_add]
  rw [show (2 + 2 : K) = 4 by norm_num, ← two_smul K, smul_smul]
  congr 1
  by_cases h2 : (2 : K) = 0
  · simp [h2]
  · rw [show (4 : K) = 2 * 2 by ring, mul_inv, mul_assoc, inv_mul_cancel₀ h2, mul_one]

lemma restrictedCoroot_of_pairingIn_zero [P.IsCrystallographic] {σ : P.Aut} {i : ι}
    (h0 : P.pairingIn ℤ i (σ.indexEquiv i) = 0) :
    P.restrictedCoroot σ i = (2 : K)⁻¹ • (P.coroot i - P.coroot (σ.indexEquiv i)) := by
  have hp : P.pairing i (σ.indexEquiv i) = 0 := by rw [← P.algebraMap_pairingIn ℤ, h0]; simp
  rw [restrictedCoroot, hp, sub_zero]

lemma restrictedCoroot_of_pairingIn_one [P.IsCrystallographic] {σ : P.Aut} {i : ι}
    (h1 : P.pairingIn ℤ i (σ.indexEquiv i) = 1) :
    P.restrictedCoroot σ i = P.coroot i - P.coroot (σ.indexEquiv i) := by
  have hp : P.pairing i (σ.indexEquiv i) = 1 := by rw [← P.algebraMap_pairingIn ℤ, h1]; simp
  rw [restrictedCoroot, hp]; norm_num

@[simp] lemma unmultipliableRestrictedCoroot_of_pairingIn_eq_one [P.IsCrystallographic]
    {σ : P.Aut} {i : ι} (h1 : P.pairingIn ℤ i (σ.indexEquiv i) = 1) :
    P.unmultipliableRestrictedCoroot σ i = (2 : K)⁻¹ • P.restrictedCoroot σ i :=
  ite_eq_left h1

@[simp] lemma unmultipliableRestrictedCoroot_of_pairingIn_ne_one [P.IsCrystallographic]
    {σ : P.Aut} {i : ι} (hne : P.pairingIn ℤ i (σ.indexEquiv i) ≠ 1) :
    P.unmultipliableRestrictedCoroot σ i = P.restrictedCoroot σ i :=
  ite_eq_right hne

lemma restrictedCoroot_mem_antiFixedCoweightSubmodule {P : RootPairing ι K M N} {σ : P.Aut}
    (hσ : P.IsRootInvolution σ) (i : ι) :
    P.restrictedCoroot σ i ∈ P.antiFixedCoweightSubmodule σ := by
  rw [mem_antiFixedCoweightSubmodule, restrictedCoroot, map_smul, map_sub,
    hσ.coweightEquiv_coroot, hσ.coweightEquiv_coroot, hσ.indexEquiv_apply_self, ← smul_neg, neg_sub]

lemma unmultipliableRestrictedCoroot_mem_antiFixedCoweightSubmodule [P.IsCrystallographic]
    {σ : P.Aut} (hσ : P.IsRootInvolution σ) (i : ι) :
    P.unmultipliableRestrictedCoroot σ i ∈ P.antiFixedCoweightSubmodule σ := by
  rw [unmultipliableRestrictedCoroot]; split_ifs
  · exact Submodule.smul_mem _ _ (P.restrictedCoroot_mem_antiFixedCoweightSubmodule hσ i)
  · exact P.restrictedCoroot_mem_antiFixedCoweightSubmodule hσ i

end InvolutionCoroots
end RootPairing
