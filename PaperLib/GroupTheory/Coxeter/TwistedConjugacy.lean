module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ExtendedDemazure
public import PaperLib.GroupTheory.Coxeter.CosetInterval
public import PaperLib.GroupTheory.Coxeter.ParabolicLattice
public import PaperLib.GroupTheory.Coxeter.TitsCone

import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Twisted Support, Elliptic Elements, Geck–Pfeiffer Reduction, and Straight Elements

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on `(W, B)` and let `θ : Equiv.Perm B`
be a permutation of `B` (often a diagram automorphism `hθ : M.IsDiagramAutomorphism θ`). This module
develops the twisted-conjugacy and Geck–Pfeiffer reduction infrastructure for `W` and for the
extended Coxeter semidirect product `W ⋊[diagramAutHom cs α hα] Ω`:

1. **Twisted parabolic support and twisted elliptic elements**:
   `cs.twistedSupport θ w := ⋃ n : ℤ, ⇑(θ ^ n) '' cs.support w` is the smallest `θ`-stable subset
   `J : Set B` with `w ∈ cs.parabolic J`, and `cs.IsTwistedElliptic θ w` holds if and only if
   `cs.twistedSupport θ w = Set.univ`.
2. **Twisted conjugacy and minimal-length representatives**:
   `cs.TwistedConj hθ w w'` (`w' = x * w * (cs.diagramAut hθ x)⁻¹`) is an equivalence relation, and
   every `θ`-twisted conjugacy class admits a minimal-length element `cs.IsMinTwistedConj hθ w'`.
3. **Simple conjugation trichotomy and strong Bruhat drop**:
   for all `i, j : B` and `w : W`, `cs.length (cs.simple i * w * cs.simple j)` equals
   `cs.length w + 2`, `cs.length w`, or `cs.length w - 2`; in the drop case
   `cs.length (cs.simple i * w * cs.simple j) + 2 = cs.length w`, both `cs.simple i * w` and
   `w * cs.simple j` drop length by `1`, and `cs.BruhatLT (cs.simple i * w * cs.simple j) w`
   is equivalent to `cs.length (cs.simple i * w * cs.simple j) + 2 = cs.length w`.
4. **Geck–Pfeiffer reduction and induction**:
   defines `cs.TwistedStep θ`, `cs.TwistedReduces θ`, `cs.TwistedCyclicStep θ`, and
   `cs.TwistedCyclicShift θ`, characterizes `TwistedCyclicShift` via length preservation and mutual
   reachability, establishes the step-before-drop lemma, and proves the Geck–Pfeiffer inductive
   eliminator `cs.twistedReduces_induction`.
5. **Extended Coxeter semidirect products and straight elements**:
   lifts strict Bruhat order (`ExtendedBruhatLT`), Geck–Pfeiffer reduction (`ExtendedSimpleStep`,
   `ExtendedReduces`, `ExtendedCyclicShift`), and `extendedReduces_induction` to
   `W ⋊[diagramAutHom cs α hα] Ω`, defines `IsExtendedStraight` (`ℓ(w ^ n) = n * ℓ(w)`), and
   proves that every straight element has minimal length in its conjugacy class
   (`IsExtendedStraight.length_le_conj`) and that straightness propagates to conjugates of at most
   the same length (`IsExtendedStraight.conj_of_length_le`).
6. **Concrete `[Nontrivial]` witnesses**:
   on `TauCeti.permCoxeterSystem 3` (`S₃`), exhibits elliptic vs. non-elliptic elements, a
   nontrivial `TwistedCyclicShift`, and a strict `+ 2` length drop; on
   `CoxeterMatrix.infiniteDihedral`, exhibits nontrivial positive-length straight elements (both in
   `W` and with nontrivial `Ω`-component) alongside a non-straight element.

## Main declarations

* `CoxeterSystem.twistedSupport`, `CoxeterSystem.IsTwistedElliptic`,
  `CoxeterSystem.mem_parabolic_iff_twistedSupport_subset`,
  `CoxeterSystem.isTwistedElliptic_iff_twistedSupport_eq_univ`: twisted support and twisted elliptic
  elements.
* `CoxeterSystem.TwistedConj`, `CoxeterSystem.equivalence_twistedConj`,
  `CoxeterSystem.IsMinTwistedConj`, `CoxeterSystem.exists_isMinTwistedConj`: twisted conjugacy and
  existence of minimal-length twisted conjugates.
* `CoxeterSystem.length_simple_mul_mul_simple_trichotomy`,
  `CoxeterSystem.bruhatLT_simple_mul_mul_simple_iff`: simple-conjugation length trichotomy and
  strong Bruhat drop equivalence.
* `CoxeterSystem.TwistedStep`, `CoxeterSystem.TwistedReduces`,
  `CoxeterSystem.TwistedCyclicStep`, `CoxeterSystem.TwistedCyclicShift`,
  `CoxeterSystem.twistedCyclicShift_iff_twistedReduces_and_length_eq`,
  `CoxeterSystem.exists_twistedCyclicShift_length_add_two_of_length_lt`,
  `CoxeterSystem.twistedReduces_induction`: Geck–Pfeiffer reduction and induction.
* `AlgebraicGeometry.Parahoric.ExtendedBruhatLT`,
  `AlgebraicGeometry.Parahoric.ExtendedSimpleStep`, `AlgebraicGeometry.Parahoric.ExtendedReduces`,
  `AlgebraicGeometry.Parahoric.ExtendedCyclicStep`,
  `AlgebraicGeometry.Parahoric.ExtendedCyclicShift`,
  `AlgebraicGeometry.Parahoric.extendedBruhatLT_inl_simple_conj_iff`,
  `AlgebraicGeometry.Parahoric.extendedCyclicShift_iff_extendedReduces_and_length_eq`,
  `AlgebraicGeometry.Parahoric.extendedReduces_induction`: extended Geck–Pfeiffer theory.
* `AlgebraicGeometry.Parahoric.IsExtendedStraight`,
  `AlgebraicGeometry.Parahoric.extendedLength_pow_le`,
  `AlgebraicGeometry.Parahoric.IsExtendedStraight.length_le_conj`,
  `AlgebraicGeometry.Parahoric.IsExtendedStraight.conj_of_length_le`,
  `AlgebraicGeometry.Parahoric.IsExtendedStraight.of_extendedCyclicShift`: straight elements.
-/

public section

namespace CoxeterSystem

/-! ### Twisted parabolic support and twisted elliptic elements -/

section TwistedSupport

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The `θ`-twisted parabolic support of `w : W`: the union of the `θ`-orbits of `cs.support w`. -/
def twistedSupport (θ : Equiv.Perm B) (w : W) : Set B :=
  ⋃ n : ℤ, ⇑(θ ^ n) '' cs.support w

/-- Definitional unfolding of `CoxeterSystem.twistedSupport`. -/
theorem twistedSupport_def (θ : Equiv.Perm B) (w : W) :
    cs.twistedSupport θ w = ⋃ n : ℤ, ⇑(θ ^ n) '' cs.support w := (rfl)

/-- Membership in `cs.twistedSupport θ w` is equivalent to some `θ ^ n` sending the index into
`cs.support w`. -/
@[simp, grind =]
theorem mem_twistedSupport_iff {θ : Equiv.Perm B} {w : W} {i : B} :
    i ∈ cs.twistedSupport θ w ↔ ∃ n : ℤ, (θ ^ n) i ∈ cs.support w := by
  rw [twistedSupport_def, Set.mem_iUnion]
  constructor
  · rintro ⟨n, j, hj, rfl⟩
    exact ⟨-n, by simpa [← Equiv.Perm.mul_apply, ← zpow_add] using hj⟩
  · rintro ⟨n, hn⟩
    refine ⟨-n, (θ ^ n) i, hn, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

/-- The ordinary parabolic support of `w` is contained in `cs.twistedSupport θ w`. -/
theorem support_subset_twistedSupport (θ : Equiv.Perm B) (w : W) :
    cs.support w ⊆ cs.twistedSupport θ w :=
  fun i hi ↦ cs.mem_twistedSupport_iff.mpr ⟨0, by simpa using hi⟩

/-- `cs.twistedSupport θ w` is invariant under `θ`. -/
@[simp, grind =]
theorem image_twistedSupport (θ : Equiv.Perm B) (w : W) :
    ⇑θ '' cs.twistedSupport θ w = cs.twistedSupport θ w := by
  ext i
  simp only [Set.mem_image, mem_twistedSupport_iff]
  constructor
  · rintro ⟨j, ⟨n, hn⟩, rfl⟩
    refine ⟨n - 1, ?_⟩
    rwa [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply θ⁻¹ θ, inv_mul_cancel, Equiv.Perm.one_apply]
  · rintro ⟨n, hn⟩
    refine ⟨θ⁻¹ i, ⟨n + 1, ?_⟩, ?_⟩
    · rwa [zpow_add_one, Equiv.Perm.mul_apply,
        ← Equiv.Perm.mul_apply θ θ⁻¹, mul_inv_cancel, Equiv.Perm.one_apply]
    · rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- The preimage of `cs.twistedSupport θ w` under `θ` equals `cs.twistedSupport θ w`. -/
@[simp, grind =]
theorem preimage_twistedSupport (θ : Equiv.Perm B) (w : W) :
    ⇑θ ⁻¹' cs.twistedSupport θ w = cs.twistedSupport θ w := by
  ext i
  conv_lhs => rw [← cs.image_twistedSupport θ w]
  exact θ.injective.mem_set_image

/-- For the identity permutation `Equiv.refl B`, twisted support reduces to ordinary parabolic
support. -/
theorem twistedSupport_refl (w : W) :
    cs.twistedSupport (Equiv.refl B) w = cs.support w := by
  change cs.twistedSupport (1 : Equiv.Perm B) w = cs.support w
  ext i
  simp

/-- For the identity permutation `1 : Equiv.Perm B`, twisted support reduces to ordinary parabolic
support. -/
@[simp, grind =]
theorem twistedSupport_one_perm (w : W) :
    cs.twistedSupport (1 : Equiv.Perm B) w = cs.support w :=
  cs.twistedSupport_refl w

/-- The twisted parabolic support of `1 : W` is empty. -/
@[simp, grind =]
theorem twistedSupport_one (θ : Equiv.Perm B) : cs.twistedSupport θ 1 = ∅ := by
  ext i
  simp

/-- Group inversion preserves twisted parabolic support. -/
@[simp, grind =]
theorem twistedSupport_inv (θ : Equiv.Perm B) (w : W) :
    cs.twistedSupport θ w⁻¹ = cs.twistedSupport θ w := by
  ext i
  simp

/-- The twisted parabolic support of `w` is empty if and only if `w = 1`. -/
@[simp, grind =]
theorem twistedSupport_eq_empty_iff {θ : Equiv.Perm B} {w : W} :
    cs.twistedSupport θ w = ∅ ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cs.twistedSupport_one θ⟩
  rw [← cs.support_eq_empty_iff]
  exact Set.eq_empty_of_subset (cs.support_subset_twistedSupport θ w) h

/-- Every element `w : W` lies in the standard parabolic subgroup generated by its twisted
parabolic support. -/
theorem mem_parabolic_twistedSupport (θ : Equiv.Perm B) (w : W) :
    w ∈ cs.parabolic (cs.twistedSupport θ w) :=
  cs.mem_parabolic_iff_support_subset.mpr (cs.support_subset_twistedSupport θ w)

private lemma image_zpow_eq_of_image_eq {θ : Equiv.Perm B} {J : Set B} (hJ : ⇑θ '' J = J)
    (n : ℤ) : ⇑(θ ^ n) '' J = J := by
  have hJ_inv : ⇑(θ⁻¹) '' J = J := by
    ext i
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [← hJ] at hj
      rcases hj with ⟨k, hk, rfl⟩
      rwa [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · intro hi
      refine ⟨θ i, hJ ▸ Set.mem_image_of_mem θ hi, ?_⟩
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have hnat : ∀ (φ : Equiv.Perm B), ⇑φ '' J = J → ∀ k : ℕ, ⇑(φ ^ k) '' J = J := by
    intro φ hφ k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.coe_mul, Set.image_comp, ih, hφ]
  cases n with
  | ofNat k => exact hnat θ hJ k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    exact hnat θ⁻¹ hJ_inv (k + 1)

/-- Minimality of `cs.twistedSupport θ w`: for any `θ`-stable index set `J`, `w ∈ cs.parabolic J`
if and only if `cs.twistedSupport θ w ⊆ J`. -/
theorem mem_parabolic_iff_twistedSupport_subset {θ : Equiv.Perm B} {J : Set B}
    (hJ : ⇑θ '' J = J) {w : W} :
    w ∈ cs.parabolic J ↔ cs.twistedSupport θ w ⊆ J := by
  constructor
  · intro hw i hi
    obtain ⟨n, hn⟩ := cs.mem_twistedSupport_iff.mp hi
    have hsub := cs.mem_parabolic_iff_support_subset.mp hw
    have hmem : (θ ^ (-n)) ((θ ^ n) i) ∈ ⇑(θ ^ (-n)) '' J :=
      Set.mem_image_of_mem _ (hsub hn)
    rw [image_zpow_eq_of_image_eq hJ (-n), ← Equiv.Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Equiv.Perm.one_apply] at hmem
    exact hmem
  · intro hsub
    exact cs.mem_parabolic_iff_support_subset.mpr
      ((cs.support_subset_twistedSupport θ w).trans hsub)

/-- An element `w : W` is `θ`-twisted elliptic if no proper `θ`-stable standard parabolic subgroup
contains `w`. -/
def IsTwistedElliptic (θ : Equiv.Perm B) (w : W) : Prop :=
  ¬ ∃ J : Set B, J ≠ Set.univ ∧ ⇑θ '' J = J ∧ w ∈ cs.parabolic J

/-- Definitional unfolding of `CoxeterSystem.IsTwistedElliptic`. -/
theorem isTwistedElliptic_def (θ : Equiv.Perm B) (w : W) :
    cs.IsTwistedElliptic θ w =
      ¬ ∃ J : Set B, J ≠ Set.univ ∧ ⇑θ '' J = J ∧ w ∈ cs.parabolic J := (rfl)

/-- Universal characterization of `cs.IsTwistedElliptic`: every `θ`-stable subset `J` whose
parabolic subgroup contains `w` equals `Set.univ`. -/
theorem isTwistedElliptic_iff {θ : Equiv.Perm B} {w : W} :
    cs.IsTwistedElliptic θ w ↔ ∀ J : Set B, ⇑θ '' J = J → w ∈ cs.parabolic J → J = Set.univ := by
  rw [isTwistedElliptic_def]
  push Not
  constructor
  · intro h J hJ hw
    by_contra hne
    exact h J hne hJ hw
  · intro h J hne hJ hw
    exact hne (h J hJ hw)

/-- An element `w : W` is `θ`-twisted elliptic if and only if its twisted parabolic support equals
`Set.univ`. -/
theorem isTwistedElliptic_iff_twistedSupport_eq_univ {θ : Equiv.Perm B} {w : W} :
    cs.IsTwistedElliptic θ w ↔ cs.twistedSupport θ w = Set.univ := by
  rw [cs.isTwistedElliptic_iff]
  constructor
  · intro h
    exact h (cs.twistedSupport θ w) (cs.image_twistedSupport θ w)
      (cs.mem_parabolic_twistedSupport θ w)
  · intro huniv J hJ hw
    exact Set.eq_univ_of_univ_subset
      (huniv ▸ (cs.mem_parabolic_iff_twistedSupport_subset hJ).mp hw)

/-- Group inversion preserves `θ`-twisted ellipticity. -/
@[simp]
theorem isTwistedElliptic_inv_iff {θ : Equiv.Perm B} {w : W} :
    cs.IsTwistedElliptic θ w⁻¹ ↔ cs.IsTwistedElliptic θ w := by
  simp [cs.isTwistedElliptic_iff_twistedSupport_eq_univ]

end TwistedSupport

/-! ### Twisted conjugacy and minimal-length twisted conjugates -/

section TwistedConjugacy

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `θ`-twisted conjugacy on `W`: `w'` is `θ`-twisted conjugate to `w` if there exists `x : W`
with `w' = x * w * (cs.diagramAut hθ x)⁻¹`. -/
def TwistedConj {θ : Equiv.Perm B} (hθ : M.IsDiagramAutomorphism θ) (w w' : W) : Prop :=
  ∃ x : W, w' = x * w * (cs.diagramAut hθ x)⁻¹

/-- Definitional unfolding of `CoxeterSystem.TwistedConj`. -/
theorem twistedConj_def {θ : Equiv.Perm B} (hθ : M.IsDiagramAutomorphism θ) (w w' : W) :
    cs.TwistedConj hθ w w' = ∃ x : W, w' = x * w * (cs.diagramAut hθ x)⁻¹ := (rfl)

/-- Characterization of `CoxeterSystem.TwistedConj`. -/
@[grind =]
theorem twistedConj_iff {θ : Equiv.Perm B} {hθ : M.IsDiagramAutomorphism θ} {w w' : W} :
    cs.TwistedConj hθ w w' ↔ ∃ x : W, w' = x * w * (cs.diagramAut hθ x)⁻¹ := Iff.rfl

/-- Reflexivity of `CoxeterSystem.TwistedConj`. -/
@[refl]
theorem twistedConj_refl {θ : Equiv.Perm B} (hθ : M.IsDiagramAutomorphism θ) (w : W) :
    cs.TwistedConj hθ w w :=
  ⟨1, by simp⟩

/-- Symmetry of `CoxeterSystem.TwistedConj`. -/
@[symm]
theorem twistedConj_symm {θ : Equiv.Perm B} {hθ : M.IsDiagramAutomorphism θ} {w w' : W}
    (h : cs.TwistedConj hθ w w') : cs.TwistedConj hθ w' w := by
  obtain ⟨x, rfl⟩ := h
  refine ⟨x⁻¹, ?_⟩
  rw [map_inv, inv_inv]
  group

/-- Transitivity of `CoxeterSystem.TwistedConj`. -/
@[trans]
theorem twistedConj_trans {θ : Equiv.Perm B} {hθ : M.IsDiagramAutomorphism θ} {w₁ w₂ w₃ : W}
    (h₁₂ : cs.TwistedConj hθ w₁ w₂) (h₂₃ : cs.TwistedConj hθ w₂ w₃) :
    cs.TwistedConj hθ w₁ w₃ := by
  obtain ⟨x, rfl⟩ := h₁₂
  obtain ⟨y, rfl⟩ := h₂₃
  refine ⟨y * x, ?_⟩
  rw [map_mul, mul_inv_rev]
  group

/-- `cs.TwistedConj hθ` is an equivalence relation on `W`. -/
theorem equivalence_twistedConj {θ : Equiv.Perm B} (hθ : M.IsDiagramAutomorphism θ) :
    Equivalence (cs.TwistedConj hθ) :=
  ⟨cs.twistedConj_refl hθ, fun h ↦ cs.twistedConj_symm h, fun h₁ h₂ ↦ cs.twistedConj_trans h₁ h₂⟩

/-- Simple twisted conjugation `w ↦ s_i * w * s_{θ(i)}` stays within the `θ`-twisted conjugacy
class of `w`. -/
theorem twistedConj_simple {θ : Equiv.Perm B} (hθ : M.IsDiagramAutomorphism θ) (w : W) (i : B) :
    cs.TwistedConj hθ w (cs.simple i * w * cs.simple (θ i)) :=
  ⟨cs.simple i, by rw [cs.diagramAut_apply_simple hθ i, cs.inv_simple]⟩

/-- An element `w : W` has minimal length in its `θ`-twisted conjugacy class. -/
def IsMinTwistedConj {θ : Equiv.Perm B} (hθ : M.IsDiagramAutomorphism θ) (w : W) : Prop :=
  ∀ w' : W, cs.TwistedConj hθ w w' → cs.length w ≤ cs.length w'

/-- Definitional unfolding of `CoxeterSystem.IsMinTwistedConj`. -/
theorem isMinTwistedConj_def {θ : Equiv.Perm B} (hθ : M.IsDiagramAutomorphism θ) (w : W) :
    cs.IsMinTwistedConj hθ w = ∀ w' : W, cs.TwistedConj hθ w w' → cs.length w ≤ cs.length w' :=
  (rfl)

/-- Characterization of `CoxeterSystem.IsMinTwistedConj`. -/
@[grind =]
theorem isMinTwistedConj_iff {θ : Equiv.Perm B} {hθ : M.IsDiagramAutomorphism θ} {w : W} :
    cs.IsMinTwistedConj hθ w ↔ ∀ w' : W, cs.TwistedConj hθ w w' → cs.length w ≤ cs.length w' :=
  Iff.rfl

/-- Every `θ`-twisted conjugacy class contains an element of minimal Coxeter length. -/
theorem exists_isMinTwistedConj {θ : Equiv.Perm B} (hθ : M.IsDiagramAutomorphism θ) (w : W) :
    ∃ w' : W, cs.TwistedConj hθ w w' ∧ cs.IsMinTwistedConj hθ w' := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ u : W, cs.TwistedConj hθ w u ∧ cs.length u = n
  have hex : ∃ n : ℕ, P n := ⟨cs.length w, w, cs.twistedConj_refl hθ w, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨w', hw', hlen⟩ := Nat.find_spec hex
  refine ⟨w', hw', fun u hu ↦ ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨u, cs.twistedConj_trans hw' hu, rfl⟩

end TwistedConjugacy

/-! ### Simple conjugation length trichotomy and strong Bruhat drop -/

section SimpleConjTrichotomy

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Simple conjugation length trichotomy**: for any `i, j : B` and `w : W`, the length of
`s_i * w * s_j` equals `ℓ(w) + 2`, `ℓ(w)`, or `ℓ(w) - 2`. -/
theorem length_simple_mul_mul_simple_trichotomy (i j : B) (w : W) :
    cs.length (cs.simple i * w * cs.simple j) = cs.length w + 2 ∨
      cs.length (cs.simple i * w * cs.simple j) = cs.length w ∨
      cs.length (cs.simple i * w * cs.simple j) + 2 = cs.length w := by
  rcases cs.length_simple_mul w i with h₁ | h₁ <;>
    rcases cs.length_mul_simple (cs.simple i * w) j with h₂ | h₂ <;>
    omega

/-- In the `+ 2` length-drop case `ℓ(s_i * w * s_j) + 2 = ℓ(w)`, left multiplication by `s_i`
shortens `w` by `1`. -/
theorem length_simple_mul_of_length_simple_mul_mul_simple_add_two {i j : B} {w : W}
    (h : cs.length (cs.simple i * w * cs.simple j) + 2 = cs.length w) :
    cs.length (cs.simple i * w) + 1 = cs.length w := by
  rcases cs.length_simple_mul w i with h₁ | h₁ <;>
    rcases cs.length_mul_simple (cs.simple i * w) j with h₂ | h₂ <;>
    omega

/-- In the `+ 2` length-drop case `ℓ(s_i * w * s_j) + 2 = ℓ(w)`, right multiplication by `s_j`
shortens `w` by `1`. -/
theorem length_mul_simple_of_length_simple_mul_mul_simple_add_two {i j : B} {w : W}
    (h : cs.length (cs.simple i * w * cs.simple j) + 2 = cs.length w) :
    cs.length (w * cs.simple j) + 1 = cs.length w := by
  rw [mul_assoc] at h
  rcases cs.length_mul_simple w j with h₁ | h₁ <;>
    rcases cs.length_simple_mul (w * cs.simple j) i with h₂ | h₂ <;>
    omega

/-- **Strong Bruhat drop under simple conjugation**: `s_i * w * s_j < w` in the strong Bruhat
order if and only if `ℓ(s_i * w * s_j) + 2 = ℓ(w)`. -/
theorem bruhatLT_simple_mul_mul_simple_iff {i j : B} {w : W} :
    cs.BruhatLT (cs.simple i * w * cs.simple j) w ↔
      cs.length (cs.simple i * w * cs.simple j) + 2 = cs.length w := by
  constructor
  · intro hlt
    have hlen := hlt.length_lt
    rcases cs.length_simple_mul_mul_simple_trichotomy i j w with h | h | h
    · omega
    · omega
    · exact h
  · intro hdrop
    have hleft : cs.length (cs.simple i * w) + 1 = cs.length w :=
      cs.length_simple_mul_of_length_simple_mul_mul_simple_add_two hdrop
    have hlt₁ : cs.BruhatLT (cs.simple i * w * cs.simple j) (cs.simple i * w) := by
      rcases cs.bruhatLT_mul_simple_or_mul_simple_bruhatLT (cs.simple i * w) j with h | h
      · exact h
      · exfalso
        have := h.length_lt
        omega
    have hlt₂ : cs.BruhatLT (cs.simple i * w) w := by
      rcases cs.bruhatLT_simple_mul_or_simple_mul_bruhatLT w i with h | h
      · exact h
      · exfalso
        have := h.length_lt
        omega
    exact hlt₁.trans hlt₂

end SimpleConjTrichotomy

/-! ### Geck–Pfeiffer reduction, cyclic shifts, and induction -/

section GeckPfeiffer

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- One Geck–Pfeiffer step under `θ : Equiv.Perm B`: `w' = s_i * w * s_{θ(i)}` with
`ℓ(w') ≤ ℓ(w)`. -/
def TwistedStep (θ : Equiv.Perm B) (w w' : W) : Prop :=
  ∃ i : B, w' = cs.simple i * w * cs.simple (θ i) ∧ cs.length w' ≤ cs.length w

/-- Definitional unfolding of `CoxeterSystem.TwistedStep`. -/
theorem twistedStep_def (θ : Equiv.Perm B) (w w' : W) :
    cs.TwistedStep θ w w' =
      ∃ i : B, w' = cs.simple i * w * cs.simple (θ i) ∧ cs.length w' ≤ cs.length w := (rfl)

/-- Geck–Pfeiffer reduction `w →_θ* w'`: the reflexive transitive closure of
`CoxeterSystem.TwistedStep`. -/
def TwistedReduces (θ : Equiv.Perm B) : W → W → Prop :=
  Relation.ReflTransGen (cs.TwistedStep θ)

/-- Definitional unfolding of `CoxeterSystem.TwistedReduces`. -/
theorem twistedReduces_def (θ : Equiv.Perm B) :
    cs.TwistedReduces θ = Relation.ReflTransGen (cs.TwistedStep θ) := (rfl)

/-- One length-preserving `θ`-twisted cyclic step: `w' = s_i * w * s_{θ(i)}` with
`ℓ(w') = ℓ(w)`. -/
def TwistedCyclicStep (θ : Equiv.Perm B) (w w' : W) : Prop :=
  ∃ i : B, w' = cs.simple i * w * cs.simple (θ i) ∧ cs.length w' = cs.length w

/-- Definitional unfolding of `CoxeterSystem.TwistedCyclicStep`. -/
theorem twistedCyclicStep_def (θ : Equiv.Perm B) (w w' : W) :
    cs.TwistedCyclicStep θ w w' =
      ∃ i : B, w' = cs.simple i * w * cs.simple (θ i) ∧ cs.length w' = cs.length w := (rfl)

/-- `θ`-twisted cyclic shift equivalence: the reflexive transitive closure of
`CoxeterSystem.TwistedCyclicStep`. -/
def TwistedCyclicShift (θ : Equiv.Perm B) : W → W → Prop :=
  Relation.ReflTransGen (cs.TwistedCyclicStep θ)

/-- Definitional unfolding of `CoxeterSystem.TwistedCyclicShift`. -/
theorem twistedCyclicShift_def (θ : Equiv.Perm B) :
    cs.TwistedCyclicShift θ = Relation.ReflTransGen (cs.TwistedCyclicStep θ) := (rfl)

/-- Reflexivity of `CoxeterSystem.TwistedReduces`. -/
@[refl]
theorem twistedReduces_refl (θ : Equiv.Perm B) (w : W) : cs.TwistedReduces θ w w :=
  Relation.ReflTransGen.refl

/-- Transitivity of `CoxeterSystem.TwistedReduces`. -/
@[trans]
theorem twistedReduces_trans {θ : Equiv.Perm B} {w₁ w₂ w₃ : W}
    (h₁₂ : cs.TwistedReduces θ w₁ w₂) (h₂₃ : cs.TwistedReduces θ w₂ w₃) :
    cs.TwistedReduces θ w₁ w₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Reflexivity of `CoxeterSystem.TwistedCyclicShift`. -/
@[refl]
theorem twistedCyclicShift_refl (θ : Equiv.Perm B) (w : W) : cs.TwistedCyclicShift θ w w :=
  Relation.ReflTransGen.refl

private lemma twistedCyclicStep_symm {θ : Equiv.Perm B} {w w' : W}
    (h : cs.TwistedCyclicStep θ w w') : cs.TwistedCyclicStep θ w' w := by
  obtain ⟨i, rfl, hlen⟩ := h
  refine ⟨i, ?_, hlen.symm⟩
  calc
    w = (cs.simple i * cs.simple i) * w * (cs.simple (θ i) * cs.simple (θ i)) := by
        rw [cs.simple_mul_simple_self, cs.simple_mul_simple_self, one_mul, mul_one]
    _ = cs.simple i * (cs.simple i * w * cs.simple (θ i)) * cs.simple (θ i) := by
        simp [mul_assoc]

/-- Symmetry of `CoxeterSystem.TwistedCyclicShift`. -/
@[symm]
theorem twistedCyclicShift_symm {θ : Equiv.Perm B} {w w' : W}
    (h : cs.TwistedCyclicShift θ w w') : cs.TwistedCyclicShift θ w' w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hstep _ ih =>
    exact Relation.ReflTransGen.trans ih
      (Relation.ReflTransGen.single (twistedCyclicStep_symm cs hstep))

/-- Transitivity of `CoxeterSystem.TwistedCyclicShift`. -/
@[trans]
theorem twistedCyclicShift_trans {θ : Equiv.Perm B} {w₁ w₂ w₃ : W}
    (h₁₂ : cs.TwistedCyclicShift θ w₁ w₂) (h₂₃ : cs.TwistedCyclicShift θ w₂ w₃) :
    cs.TwistedCyclicShift θ w₁ w₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- `cs.TwistedCyclicShift θ` is an equivalence relation on `W`. -/
theorem equivalence_twistedCyclicShift (θ : Equiv.Perm B) :
    Equivalence (cs.TwistedCyclicShift θ) :=
  ⟨cs.twistedCyclicShift_refl θ,
    fun h ↦ cs.twistedCyclicShift_symm h,
    fun h₁ h₂ ↦ cs.twistedCyclicShift_trans h₁ h₂⟩

section GeckPfeifferDot

variable {cs}

/-- Coxeter length is non-increasing along `cs.TwistedReduces θ`. -/
theorem TwistedReduces.length_le {θ : Equiv.Perm B} {w w' : W}
    (h : cs.TwistedReduces θ w w') : cs.length w' ≤ cs.length w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    obtain ⟨_, _, hlen⟩ := hstep
    exact hlen.trans ih

/-- Under a diagram automorphism `hθ`, `cs.TwistedReduces θ` stays in the `θ`-twisted conjugacy
class. -/
theorem TwistedReduces.twistedConj {θ : Equiv.Perm B} (hθ : M.IsDiagramAutomorphism θ)
    {w w' : W} (h : cs.TwistedReduces θ w w') : cs.TwistedConj hθ w w' := by
  induction h with
  | refl => exact cs.twistedConj_refl hθ w
  | tail _ hstep ih =>
    obtain ⟨i, rfl, -⟩ := hstep
    exact cs.twistedConj_trans ih (cs.twistedConj_simple hθ _ i)

/-- Every `θ`-twisted cyclic shift is in particular a `θ`-twisted reduction. -/
theorem TwistedCyclicShift.twistedReduces {θ : Equiv.Perm B} {w w' : W}
    (h : cs.TwistedCyclicShift θ w w') : cs.TwistedReduces θ w w' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨i, heq, hlen⟩ ↦ ⟨i, heq, hlen.le⟩) _ _ h

/-- `θ`-twisted cyclic shifts preserve Coxeter length. -/
theorem TwistedCyclicShift.length_eq {θ : Equiv.Perm B} {w w' : W}
    (h : cs.TwistedCyclicShift θ w w') : cs.length w = cs.length w' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨_, _, hlen⟩ := hstep
    exact ih.trans hlen.symm

end GeckPfeifferDot

/-- A `θ`-twisted cyclic shift from `w` to `w'` is equivalent to `cs.TwistedReduces θ w w'`
together with equality of lengths `cs.length w = cs.length w'`. -/
theorem twistedCyclicShift_iff_twistedReduces_and_length_eq {θ : Equiv.Perm B} {w w' : W} :
    cs.TwistedCyclicShift θ w w' ↔
      cs.TwistedReduces θ w w' ∧ cs.length w = cs.length w' := by
  constructor
  · intro h
    exact ⟨h.twistedReduces, h.length_eq⟩
  · rintro ⟨hred, hlen⟩
    induction hred with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hab hbc ih =>
      have hba : cs.length b ≤ cs.length w := TwistedReduces.length_le hab
      obtain ⟨i, rfl, hcb⟩ := hbc
      have hwb : cs.length w = cs.length b := by omega
      have hlen_step : cs.length (cs.simple i * b * cs.simple (θ i)) = cs.length b := by omega
      exact Relation.ReflTransGen.tail (ih hwb) ⟨i, rfl, hlen_step⟩

/-- Mutual `θ`-twisted reduction between `w` and `w'` is equivalent to `θ`-twisted cyclic shift
equivalence. -/
theorem twistedReduces_and_twistedReduces_iff_twistedCyclicShift {θ : Equiv.Perm B} {w w' : W} :
    cs.TwistedReduces θ w w' ∧ cs.TwistedReduces θ w' w ↔ cs.TwistedCyclicShift θ w w' := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact cs.twistedCyclicShift_iff_twistedReduces_and_length_eq.mpr
      ⟨h₁, le_antisymm h₂.length_le h₁.length_le⟩
  · intro h
    exact ⟨h.twistedReduces, (cs.twistedCyclicShift_symm h).twistedReduces⟩

/-- **Step-before-drop lemma**: whenever `cs.TwistedReduces θ w u` strictly decreases Coxeter
length, there exist `w₁ : W` and `i : B` with `cs.TwistedCyclicShift θ w w₁` and
`ℓ(s_i * w₁ * s_{θ(i)}) + 2 = ℓ(w₁)`. -/
theorem exists_twistedCyclicShift_length_add_two_of_length_lt {θ : Equiv.Perm B} {w u : W}
    (h : cs.TwistedReduces θ w u) (hlt : cs.length u < cs.length w) :
    ∃ w₁ : W, ∃ i : B, cs.TwistedCyclicShift θ w w₁ ∧
      cs.length (cs.simple i * w₁ * cs.simple (θ i)) + 2 = cs.length w₁ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hlt (lt_irrefl _)
  | @head a b hab _ ih =>
    obtain ⟨i, rfl, hlen⟩ := hab
    rcases cs.length_simple_mul_mul_simple_trichotomy i (θ i) a with htri | htri | htri
    · omega
    · obtain ⟨w₁, j, hshift, hdrop⟩ := ih (by omega)
      exact ⟨w₁, j, Relation.ReflTransGen.head ⟨i, rfl, htri⟩ hshift, hdrop⟩
    · exact ⟨a, i, Relation.ReflTransGen.refl, htri⟩

/-- **Geck–Pfeiffer inductive eliminator**: to prove `P w` for `w : W`, it suffices to handle
minimal elements under `cs.TwistedReduces θ`, length-preserving cyclic steps
`w ↦ s_i * w * s_{θ(i)}`, and `+ 2` length-drop steps via `s_i * w` and
`s_i * w * s_{θ(i)}`. -/
theorem twistedReduces_induction (θ : Equiv.Perm B) {P : W → Prop}
    (hbase : ∀ w : W, (∀ u : W, cs.TwistedReduces θ w u → cs.length w ≤ cs.length u) → P w)
    (hshift : ∀ (w : W) (i : B),
      cs.length (cs.simple i * w * cs.simple (θ i)) = cs.length w →
      P (cs.simple i * w * cs.simple (θ i)) → P w)
    (hdrop : ∀ (w : W) (i : B),
      cs.length (cs.simple i * w * cs.simple (θ i)) + 2 = cs.length w →
      P (cs.simple i * w) → P (cs.simple i * w * cs.simple (θ i)) → P w)
    (w : W) : P w := by
  suffices H : ∀ n : ℕ, ∀ v : W, cs.length v ≤ n → P v from H (cs.length w) w le_rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    refine hbase v fun u hu ↦ ?_
    have hzero : cs.length v = 0 := Nat.le_zero.mp hv
    omega
  | succ n ih =>
    intro v hv
    by_cases hmin : ∀ u : W, cs.TwistedReduces θ v u → cs.length v ≤ cs.length u
    · exact hbase v hmin
    · push Not at hmin
      obtain ⟨u, hu, hlt⟩ := hmin
      obtain ⟨w₁, i, hcyc, hdrop₁⟩ :=
        cs.exists_twistedCyclicShift_length_add_two_of_length_lt hu hlt
      have hlen_eq : cs.length v = cs.length w₁ := hcyc.length_eq
      have hleft : cs.length (cs.simple i * w₁) + 1 = cs.length w₁ :=
        cs.length_simple_mul_of_length_simple_mul_mul_simple_add_two hdrop₁
      have Pw₁ : P w₁ :=
        hdrop w₁ i hdrop₁ (ih _ (by omega)) (ih _ (by omega))
      have hback : ∀ a b : W, cs.TwistedCyclicShift θ a b → P b → P a := by
        intro a b hab Pb
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => exact Pb
        | @head x y hxy _ ihc =>
          obtain ⟨j, rfl, hlen_step⟩ := hxy
          exact hshift x j hlen_step ihc
      exact hback v w₁ hcyc Pw₁

end GeckPfeiffer

end CoxeterSystem

/-! ### Extended Coxeter semidirect products, Geck–Pfeiffer reduction, and straight elements -/

namespace AlgebraicGeometry.Parahoric

section ExtendedGeckPfeiffer

variable {B W Ω : Type*} [Group W] [Group Ω] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (α : Ω →* Equiv.Perm B)
  (hα : ∀ ω, M.IsDiagramAutomorphism (α ω))

private lemma inl_simple_conj_left (i : B) (w : W ⋊[diagramAutHom cs α hα] Ω) :
    (SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i)).left =
      cs.simple i * w.left * cs.simple (α w.right i) := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, SemidirectProduct.mul_right, map_one, MulAut.one_apply, one_mul,
    diagramAutHom_simple]

private lemma inl_simple_conj_right (i : B) (w : W ⋊[diagramAutHom cs α hα] Ω) :
    (SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i)).right =
      w.right := by
  simp

private lemma inl_simple_inv (i : B) :
    (SemidirectProduct.inl (cs.simple i) : W ⋊[diagramAutHom cs α hα] Ω)⁻¹ =
      SemidirectProduct.inl (cs.simple i) := by
  rw [← map_inv, cs.inv_simple]

/-- Strict extended Bruhat order on `W ⋊[diagramAutHom cs α hα] Ω`:
`ExtendedBruhatLE cs α hα u v ∧ u ≠ v`. -/
def ExtendedBruhatLT (u v : W ⋊[diagramAutHom cs α hα] Ω) : Prop :=
  ExtendedBruhatLE cs α hα u v ∧ u ≠ v

/-- Definitional unfolding of `ExtendedBruhatLT`. -/
theorem extendedBruhatLT_def (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedBruhatLT cs α hα u v = (ExtendedBruhatLE cs α hα u v ∧ u ≠ v) := (rfl)

/-- Componentwise characterization of `ExtendedBruhatLT`: equal `Ω`-components and
`cs.BruhatLT u.left v.left`. -/
@[grind =]
theorem extendedBruhatLT_iff_bruhatLT {u v : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedBruhatLT cs α hα u v ↔ u.right = v.right ∧ cs.BruhatLT u.left v.left := by
  rw [extendedBruhatLT_def, extendedBruhatLE_iff, cs.bruhatLT_iff]
  constructor
  · rintro ⟨⟨hr, hl⟩, hne⟩
    refine ⟨hr, hl, fun heq ↦ hne (SemidirectProduct.ext heq hr)⟩
  · rintro ⟨hr, hl, hne⟩
    exact ⟨⟨hr, hl⟩, fun heq ↦ hne (congrArg SemidirectProduct.left heq)⟩

/-- `ExtendedBruhatLT` is irreflexive. -/
@[simp]
theorem not_extendedBruhatLT_self (w : W ⋊[diagramAutHom cs α hα] Ω) :
    ¬ ExtendedBruhatLT cs α hα w w :=
  fun h ↦ h.2 rfl

/-- No element lies strictly below `1` in `ExtendedBruhatLT`. -/
@[simp]
theorem not_extendedBruhatLT_one (w : W ⋊[diagramAutHom cs α hα] Ω) :
    ¬ ExtendedBruhatLT cs α hα w 1 :=
  fun h ↦ h.2 ((extendedBruhatLE_right_one_iff cs α hα).mp h.1)

/-- Group inversion preserves `ExtendedBruhatLT`. -/
@[simp, grind =]
theorem extendedBruhatLT_inv_iff {u v : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedBruhatLT cs α hα u⁻¹ v⁻¹ ↔ ExtendedBruhatLT cs α hα u v := by
  rw [extendedBruhatLT_def, extendedBruhatLT_def, extendedBruhatLE_inv_iff, inv_inj.ne]

/-- **Strong Bruhat drop under simple conjugation in `W ⋊ Ω`**:
`inl s_i * w * inl s_i < w` in the extended Bruhat order if and only if
`ℓ(inl s_i * w * inl s_i) + 2 = ℓ(w)`. -/
theorem extendedBruhatLT_inl_simple_conj_iff (i : B) (w : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedBruhatLT cs α hα
        (SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i)) w ↔
      extendedLength cs α hα
          (SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i)) + 2 =
        extendedLength cs α hα w := by
  rw [extendedBruhatLT_iff_bruhatLT, extendedLength_def, extendedLength_def,
    inl_simple_conj_left, inl_simple_conj_right, cs.bruhatLT_simple_mul_mul_simple_iff]
  exact and_iff_right rfl

/-- One Geck–Pfeiffer simple-conjugation step in `W ⋊[diagramAutHom cs α hα] Ω`. -/
def ExtendedSimpleStep (w w' : W ⋊[diagramAutHom cs α hα] Ω) : Prop :=
  ∃ i : B, w' = SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i) ∧
    extendedLength cs α hα w' ≤ extendedLength cs α hα w

/-- Definitional unfolding of `ExtendedSimpleStep`. -/
theorem extendedSimpleStep_def (w w' : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedSimpleStep cs α hα w w' =
      ∃ i : B, w' = SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i) ∧
        extendedLength cs α hα w' ≤ extendedLength cs α hα w := (rfl)

/-- Geck–Pfeiffer reduction on `W ⋊[diagramAutHom cs α hα] Ω`. -/
def ExtendedReduces :
    (W ⋊[diagramAutHom cs α hα] Ω) → (W ⋊[diagramAutHom cs α hα] Ω) → Prop :=
  Relation.ReflTransGen (ExtendedSimpleStep cs α hα)

/-- Definitional unfolding of `ExtendedReduces`. -/
theorem extendedReduces_def :
    ExtendedReduces cs α hα = Relation.ReflTransGen (ExtendedSimpleStep cs α hα) := (rfl)

/-- One length-preserving simple-conjugation cyclic step in `W ⋊[diagramAutHom cs α hα] Ω`. -/
def ExtendedCyclicStep (w w' : W ⋊[diagramAutHom cs α hα] Ω) : Prop :=
  ∃ i : B, w' = SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i) ∧
    extendedLength cs α hα w' = extendedLength cs α hα w

/-- Definitional unfolding of `ExtendedCyclicStep`. -/
theorem extendedCyclicStep_def (w w' : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedCyclicStep cs α hα w w' =
      ∃ i : B, w' = SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i) ∧
        extendedLength cs α hα w' = extendedLength cs α hα w := (rfl)

/-- Extended cyclic shift equivalence on `W ⋊[diagramAutHom cs α hα] Ω`. -/
def ExtendedCyclicShift :
    (W ⋊[diagramAutHom cs α hα] Ω) → (W ⋊[diagramAutHom cs α hα] Ω) → Prop :=
  Relation.ReflTransGen (ExtendedCyclicStep cs α hα)

/-- Definitional unfolding of `ExtendedCyclicShift`. -/
theorem extendedCyclicShift_def :
    ExtendedCyclicShift cs α hα = Relation.ReflTransGen (ExtendedCyclicStep cs α hα) := (rfl)

private lemma extendedSimpleStep_iff_twistedStep {w w' : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedSimpleStep cs α hα w w' ↔
      w'.right = w.right ∧ cs.TwistedStep (α w.right) w.left w'.left := by
  constructor
  · rintro ⟨i, rfl, hlen⟩
    refine ⟨inl_simple_conj_right cs α hα i w, i, inl_simple_conj_left cs α hα i w, ?_⟩
    simpa [extendedLength_def, inl_simple_conj_left] using hlen
  · rintro ⟨hr, i, hl, hlen⟩
    refine ⟨i, SemidirectProduct.ext ?_ ?_, ?_⟩
    · rw [inl_simple_conj_left]; exact hl
    · rw [inl_simple_conj_right]; exact hr
    · rw [extendedLength_def, extendedLength_def]; exact hlen

private lemma extendedCyclicStep_iff_twistedCyclicStep {w w' : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedCyclicStep cs α hα w w' ↔
      w'.right = w.right ∧ cs.TwistedCyclicStep (α w.right) w.left w'.left := by
  constructor
  · rintro ⟨i, rfl, hlen⟩
    refine ⟨inl_simple_conj_right cs α hα i w, i, inl_simple_conj_left cs α hα i w, ?_⟩
    simpa [extendedLength_def, inl_simple_conj_left] using hlen
  · rintro ⟨hr, i, hl, hlen⟩
    refine ⟨i, SemidirectProduct.ext ?_ ?_, ?_⟩
    · rw [inl_simple_conj_left]; exact hl
    · rw [inl_simple_conj_right]; exact hr
    · rw [extendedLength_def, extendedLength_def]; exact hlen

/-- Characterization of `ExtendedReduces` in semidirect-product coordinates via
`CoxeterSystem.TwistedReduces`. -/
theorem extendedReduces_iff_twistedReduces {w w' : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedReduces cs α hα w w' ↔
      w'.right = w.right ∧ cs.TwistedReduces (α w.right) w.left w'.left := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨rfl, Relation.ReflTransGen.refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hbr, hbl⟩ := ih
      obtain ⟨hcr, hstep⟩ := (extendedSimpleStep_iff_twistedStep cs α hα).mp hbc
      rw [hbr] at hstep
      exact ⟨hcr.trans hbr, Relation.ReflTransGen.tail hbl hstep⟩
  · rintro ⟨hr, hred⟩
    have hlift : ∀ u : W, cs.TwistedReduces (α w.right) w.left u →
        ExtendedReduces cs α hα w ⟨u, w.right⟩ := by
      intro u hu
      induction hu with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact Relation.ReflTransGen.tail ih
          ((extendedSimpleStep_iff_twistedStep cs α hα).mpr ⟨rfl, hbc⟩)
    have hfin := hlift w'.left hred
    have heq : (⟨w'.left, w.right⟩ : W ⋊[diagramAutHom cs α hα] Ω) = w' :=
      SemidirectProduct.ext rfl hr.symm
    exact heq ▸ hfin

/-- Characterization of `ExtendedCyclicShift` in semidirect-product coordinates via
`CoxeterSystem.TwistedCyclicShift`. -/
theorem extendedCyclicShift_iff_twistedCyclicShift {w w' : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedCyclicShift cs α hα w w' ↔
      w'.right = w.right ∧ cs.TwistedCyclicShift (α w.right) w.left w'.left := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨rfl, Relation.ReflTransGen.refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hbr, hbl⟩ := ih
      obtain ⟨hcr, hstep⟩ := (extendedCyclicStep_iff_twistedCyclicStep cs α hα).mp hbc
      rw [hbr] at hstep
      exact ⟨hcr.trans hbr, Relation.ReflTransGen.tail hbl hstep⟩
  · rintro ⟨hr, hcyc⟩
    have hlift : ∀ u : W, cs.TwistedCyclicShift (α w.right) w.left u →
        ExtendedCyclicShift cs α hα w ⟨u, w.right⟩ := by
      intro u hu
      induction hu with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact Relation.ReflTransGen.tail ih
          ((extendedCyclicStep_iff_twistedCyclicStep cs α hα).mpr ⟨rfl, hbc⟩)
    have hfin := hlift w'.left hcyc
    have heq : (⟨w'.left, w.right⟩ : W ⋊[diagramAutHom cs α hα] Ω) = w' :=
      SemidirectProduct.ext rfl hr.symm
    exact heq ▸ hfin

/-- Reflexivity of `ExtendedReduces`. -/
@[refl]
theorem extendedReduces_refl (w : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedReduces cs α hα w w :=
  Relation.ReflTransGen.refl

/-- Transitivity of `ExtendedReduces`. -/
@[trans]
theorem extendedReduces_trans {w₁ w₂ w₃ : W ⋊[diagramAutHom cs α hα] Ω}
    (h₁₂ : ExtendedReduces cs α hα w₁ w₂) (h₂₃ : ExtendedReduces cs α hα w₂ w₃) :
    ExtendedReduces cs α hα w₁ w₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Reflexivity of `ExtendedCyclicShift`. -/
@[refl]
theorem extendedCyclicShift_refl (w : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedCyclicShift cs α hα w w :=
  Relation.ReflTransGen.refl

/-- Symmetry of `ExtendedCyclicShift`. -/
@[symm]
theorem extendedCyclicShift_symm {w w' : W ⋊[diagramAutHom cs α hα] Ω}
    (h : ExtendedCyclicShift cs α hα w w') : ExtendedCyclicShift cs α hα w' w := by
  rw [extendedCyclicShift_iff_twistedCyclicShift] at h ⊢
  refine ⟨h.1.symm, ?_⟩
  rw [h.1]
  exact cs.twistedCyclicShift_symm h.2

/-- Transitivity of `ExtendedCyclicShift`. -/
@[trans]
theorem extendedCyclicShift_trans {w₁ w₂ w₃ : W ⋊[diagramAutHom cs α hα] Ω}
    (h₁₂ : ExtendedCyclicShift cs α hα w₁ w₂) (h₂₃ : ExtendedCyclicShift cs α hα w₂ w₃) :
    ExtendedCyclicShift cs α hα w₁ w₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- `ExtendedCyclicShift cs α hα` is an equivalence relation on `W ⋊ Ω`. -/
theorem equivalence_extendedCyclicShift :
    Equivalence (ExtendedCyclicShift cs α hα) :=
  ⟨extendedCyclicShift_refl cs α hα,
    fun h ↦ extendedCyclicShift_symm cs α hα h,
    fun h₁ h₂ ↦ extendedCyclicShift_trans cs α hα h₁ h₂⟩

/-- `ExtendedCyclicShift` is equivalent to `ExtendedReduces` together with equality of extended
lengths. -/
theorem extendedCyclicShift_iff_extendedReduces_and_length_eq
    {w w' : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedCyclicShift cs α hα w w' ↔
      ExtendedReduces cs α hα w w' ∧ extendedLength cs α hα w = extendedLength cs α hα w' := by
  rw [extendedCyclicShift_iff_twistedCyclicShift, extendedReduces_iff_twistedReduces,
    extendedLength_def, extendedLength_def, cs.twistedCyclicShift_iff_twistedReduces_and_length_eq]
  tauto

/-- Mutual `ExtendedReduces` between `w` and `w'` is equivalent to `ExtendedCyclicShift`. -/
theorem extendedReduces_and_extendedReduces_iff_extendedCyclicShift
    {w w' : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedReduces cs α hα w w' ∧ ExtendedReduces cs α hα w' w ↔
      ExtendedCyclicShift cs α hα w w' := by
  rw [extendedReduces_iff_twistedReduces, extendedReduces_iff_twistedReduces,
    extendedCyclicShift_iff_twistedCyclicShift]
  constructor
  · rintro ⟨⟨hr, h₁⟩, ⟨-, h₂⟩⟩
    rw [hr] at h₂
    exact ⟨hr, cs.twistedReduces_and_twistedReduces_iff_twistedCyclicShift.mp ⟨h₁, h₂⟩⟩
  · rintro ⟨hr, hcyc⟩
    have hboth := cs.twistedReduces_and_twistedReduces_iff_twistedCyclicShift.mpr hcyc
    exact ⟨⟨hr, hboth.1⟩, ⟨hr.symm, hr ▸ hboth.2⟩⟩

/-- **Extended Geck–Pfeiffer inductive eliminator** on `W ⋊[diagramAutHom cs α hα] Ω`. -/
theorem extendedReduces_induction {P : W ⋊[diagramAutHom cs α hα] Ω → Prop}
    (hbase : ∀ w : W ⋊[diagramAutHom cs α hα] Ω,
      (∀ u : W ⋊[diagramAutHom cs α hα] Ω,
        ExtendedReduces cs α hα w u → extendedLength cs α hα w ≤ extendedLength cs α hα u) → P w)
    (hshift : ∀ (w : W ⋊[diagramAutHom cs α hα] Ω) (i : B),
      extendedLength cs α hα
          (SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i)) =
        extendedLength cs α hα w →
      P (SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i)) → P w)
    (hdrop : ∀ (w : W ⋊[diagramAutHom cs α hα] Ω) (i : B),
      extendedLength cs α hα
          (SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i)) + 2 =
        extendedLength cs α hα w →
      P (SemidirectProduct.inl (cs.simple i) * w) →
      P (SemidirectProduct.inl (cs.simple i) * w * SemidirectProduct.inl (cs.simple i)) → P w)
    (w : W ⋊[diagramAutHom cs α hα] Ω) : P w := by
  let ω := w.right
  suffices H : ∀ u : W, P ⟨u, ω⟩ from H w.left
  refine cs.twistedReduces_induction (α ω) (P := fun u ↦ P ⟨u, ω⟩) ?_ ?_ ?_
  · intro u hu
    refine hbase ⟨u, ω⟩ fun z hz ↦ ?_
    obtain ⟨hzr, hzl⟩ := (extendedReduces_iff_twistedReduces cs α hα).mp hz
    rw [extendedLength_def, extendedLength_def]
    exact hu z.left hzl
  · intro u i hlen Pu
    have heq : SemidirectProduct.inl (cs.simple i) * (⟨u, ω⟩ : W ⋊[diagramAutHom cs α hα] Ω) *
        SemidirectProduct.inl (cs.simple i) = ⟨cs.simple i * u * cs.simple (α ω i), ω⟩ :=
      SemidirectProduct.ext (inl_simple_conj_left cs α hα i ⟨u, ω⟩)
        (inl_simple_conj_right cs α hα i ⟨u, ω⟩)
    refine hshift ⟨u, ω⟩ i ?_ (heq ▸ Pu)
    rw [heq, extendedLength_def, extendedLength_def]
    exact hlen
  · intro u i hdrop_u Pu₁ Pu₂
    have heq₁ : SemidirectProduct.inl (cs.simple i) * (⟨u, ω⟩ : W ⋊[diagramAutHom cs α hα] Ω) =
        ⟨cs.simple i * u, ω⟩ := by
      ext <;> simp
    have heq₂ : SemidirectProduct.inl (cs.simple i) * (⟨u, ω⟩ : W ⋊[diagramAutHom cs α hα] Ω) *
        SemidirectProduct.inl (cs.simple i) = ⟨cs.simple i * u * cs.simple (α ω i), ω⟩ :=
      SemidirectProduct.ext (inl_simple_conj_left cs α hα i ⟨u, ω⟩)
        (inl_simple_conj_right cs α hα i ⟨u, ω⟩)
    refine hdrop ⟨u, ω⟩ i ?_ (heq₁ ▸ Pu₁) (heq₂ ▸ Pu₂)
    rw [heq₂, extendedLength_def, extendedLength_def]
    exact hdrop_u

/-! ### Straight elements in `W ⋊ Ω` -/

/-- An element `w` of the extended Coxeter group `W ⋊[diagramAutHom cs α hα] Ω` is *straight*
if `extendedLength cs α hα (w ^ n) = n * extendedLength cs α hα w` for all `n : ℕ`. -/
def IsExtendedStraight (w : W ⋊[diagramAutHom cs α hα] Ω) : Prop :=
  ∀ n : ℕ, extendedLength cs α hα (w ^ n) = n * extendedLength cs α hα w

/-- Definitional unfolding of `IsExtendedStraight`. -/
theorem isExtendedStraight_def (w : W ⋊[diagramAutHom cs α hα] Ω) :
    IsExtendedStraight cs α hα w =
      ∀ n : ℕ, extendedLength cs α hα (w ^ n) = n * extendedLength cs α hα w := (rfl)

/-- Characterization of `IsExtendedStraight`. -/
@[grind =]
theorem isExtendedStraight_iff {w : W ⋊[diagramAutHom cs α hα] Ω} :
    IsExtendedStraight cs α hα w ↔
      ∀ n : ℕ, extendedLength cs α hα (w ^ n) = n * extendedLength cs α hα w := Iff.rfl

/-- Subadditivity bound on powers: `ℓ(w ^ n) ≤ n * ℓ(w)` for all `n : ℕ`. -/
theorem extendedLength_pow_le (w : W ⋊[diagramAutHom cs α hα] Ω) (n : ℕ) :
    extendedLength cs α hα (w ^ n) ≤ n * extendedLength cs α hα w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (extendedLength_mul_le cs α hα (w ^ n) w).trans (Nat.add_le_add_right ih _)

/-- The identity element `1` is straight. -/
@[simp]
theorem isExtendedStraight_one : IsExtendedStraight cs α hα (1 : W ⋊[diagramAutHom cs α hα] Ω) :=
  fun n ↦ by simp

/-- Every pure diagram-automorphism element `SemidirectProduct.inr ω` is straight. -/
@[simp]
theorem isExtendedStraight_inr (ω : Ω) :
    IsExtendedStraight cs α hα (SemidirectProduct.inr ω : W ⋊[diagramAutHom cs α hα] Ω) := by
  intro n
  rw [← map_pow, extendedLength_inr, extendedLength_inr, mul_zero]

section IsExtendedStraightDot

variable {cs α hα}

private lemma extendedLength_conj_pow_bound
    (x w : W ⋊[diagramAutHom cs α hα] Ω) (k : ℕ) :
    extendedLength cs α hα (w ^ k) ≤
      extendedLength cs α hα ((x * w * x⁻¹) ^ k) + 2 * extendedLength cs α hα x := by
  have hconj : w ^ k = x⁻¹ * (x * w * x⁻¹) ^ k * x := by
    rw [conj_pow]; group
  calc
    extendedLength cs α hα (w ^ k)
        = extendedLength cs α hα (x⁻¹ * (x * w * x⁻¹) ^ k * x) := by rw [hconj]
    _ ≤ extendedLength cs α hα (x⁻¹ * (x * w * x⁻¹) ^ k) + extendedLength cs α hα x :=
        extendedLength_mul_le cs α hα _ _
    _ ≤ (extendedLength cs α hα x⁻¹ + extendedLength cs α hα ((x * w * x⁻¹) ^ k)) +
          extendedLength cs α hα x :=
        Nat.add_le_add_right (extendedLength_mul_le cs α hα _ _) _
    _ = extendedLength cs α hα ((x * w * x⁻¹) ^ k) + 2 * extendedLength cs α hα x := by
        rw [extendedLength_inv]
        omega

/-- Every straight element has minimal extended Coxeter length in its `W ⋊ Ω`-conjugacy class. -/
theorem IsExtendedStraight.length_le_conj {w : W ⋊[diagramAutHom cs α hα] Ω}
    (hw : IsExtendedStraight cs α hα w) (x : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedLength cs α hα w ≤ extendedLength cs α hα (x * w * x⁻¹) := by
  by_contra hlt
  push Not at hlt
  set n : ℕ := 2 * extendedLength cs α hα x + 1
  have hbound := extendedLength_conj_pow_bound x w n
  rw [hw n] at hbound
  have hpow := extendedLength_pow_le cs α hα (x * w * x⁻¹) n
  have hmul : n * (extendedLength cs α hα (x * w * x⁻¹) + 1) ≤ n * extendedLength cs α hα w :=
    Nat.mul_le_mul_left n hlt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

/-- Any conjugate `w' = x * w * x⁻¹` of a straight element `w` with `ℓ(w') ≤ ℓ(w)` is also
straight. -/
theorem IsExtendedStraight.conj_of_length_le {w w' x : W ⋊[diagramAutHom cs α hα] Ω}
    (hw : IsExtendedStraight cs α hα w) (hconj : w' = x * w * x⁻¹)
    (hle : extendedLength cs α hα w' ≤ extendedLength cs α hα w) :
    IsExtendedStraight cs α hα w' := by
  subst hconj
  have hlen_eq : extendedLength cs α hα (x * w * x⁻¹) = extendedLength cs α hα w :=
    le_antisymm hle (hw.length_le_conj x)
  intro n
  by_contra hne
  have hlt : extendedLength cs α hα ((x * w * x⁻¹) ^ n) <
      n * extendedLength cs α hα (x * w * x⁻¹) :=
    lt_of_le_of_ne (extendedLength_pow_le cs α hα (x * w * x⁻¹) n) hne
  set k : ℕ := 2 * extendedLength cs α hα x + 1
  have hbound := extendedLength_conj_pow_bound x w (k * n)
  rw [hw (k * n), mul_comm k n, pow_mul, ← hlen_eq] at hbound
  have hpow := extendedLength_pow_le cs α hα ((x * w * x⁻¹) ^ n) k
  have hmul : k * (extendedLength cs α hα ((x * w * x⁻¹) ^ n) + 1) ≤
      k * (n * extendedLength cs α hα (x * w * x⁻¹)) :=
    Nat.mul_le_mul_left k hlt
  rw [Nat.mul_add, Nat.mul_one, ← mul_assoc, mul_comm k n] at hmul
  omega

/-- Straightness is invariant under `ExtendedCyclicShift`. -/
theorem IsExtendedStraight.of_extendedCyclicShift {w w' : W ⋊[diagramAutHom cs α hα] Ω}
    (hw : IsExtendedStraight cs α hα w) (hcyc : ExtendedCyclicShift cs α hα w w') :
    IsExtendedStraight cs α hα w' := by
  induction hcyc with
  | refl => exact hw
  | tail _ hstep ih =>
    obtain ⟨i, rfl, hlen⟩ := hstep
    refine ih.conj_of_length_le (x := SemidirectProduct.inl (cs.simple i)) ?_ hlen.le
    rw [inl_simple_inv]

end IsExtendedStraightDot

end ExtendedGeckPfeiffer

end AlgebraicGeometry.Parahoric

/-! ### Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

namespace CoxeterSystem

private lemma permCoxeterSystem_three_isReduced_zero_one :
    (TauCeti.permCoxeterSystem 3).IsReduced [0, 1] := by
  have h := (TauCeti.permCoxeterSystem 3).isReduced_alternatingWord
    (i := (0 : Fin 2)) (i' := (1 : Fin 2)) (m := 2) (.inl (by decide))
  simpa [alternatingWord] using h

private lemma permCoxeterSystem_three_isReduced_one_zero :
    (TauCeti.permCoxeterSystem 3).IsReduced [1, 0] := by
  have h := (TauCeti.permCoxeterSystem 3).isReduced_alternatingWord
    (i := (1 : Fin 2)) (i' := (0 : Fin 2)) (m := 2) (.inl (by decide))
  simpa [alternatingWord] using h

private lemma permCoxeterSystem_three_isReduced_zero_one_zero :
    (TauCeti.permCoxeterSystem 3).IsReduced [0, 1, 0] := by
  have h := (TauCeti.permCoxeterSystem 3).isReduced_alternatingWord
    (i := (1 : Fin 2)) (i' := (0 : Fin 2)) (m := 3) (.inl (by decide))
  simpa [alternatingWord] using h

/-- Concrete `[Nontrivial]` witness on `TauCeti.permCoxeterSystem 3` (`S₃`, type `A₂`) with
`θ = Equiv.refl (Fin 2)`:
* `s₀ * s₁` is twisted elliptic (`IsTwistedElliptic`);
* `s₀` is not twisted elliptic;
* `s₀ * (s₀ * s₁) * s₀ = s₁ * s₀` gives a nontrivial `TwistedCyclicShift` (`s₀ * s₁ ≠ s₁ * s₀`);
* `s₀ * (s₀ * s₁ * s₀) * s₀ = s₁` witnesses the strict `+ 2` length drop and
  `cs.BruhatLT s₁ (s₀ * s₁ * s₀)`. -/
theorem exists_twistedConjugacy_witness_permCoxeterSystem_three :
    let cs := TauCeti.permCoxeterSystem 3
    let s₀ := cs.simple 0
    let s₁ := cs.simple 1
    let θ := Equiv.refl (Fin 2)
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.IsTwistedElliptic θ (s₀ * s₁) ∧
      ¬ cs.IsTwistedElliptic θ s₀ ∧
      s₀ * (s₀ * s₁) * s₀ = s₁ * s₀ ∧
      s₀ * s₁ ≠ s₁ * s₀ ∧
      cs.TwistedCyclicShift θ (s₀ * s₁) (s₁ * s₀) ∧
      s₀ * (s₀ * s₁ * s₀) * s₀ = s₁ ∧
      cs.length (s₀ * (s₀ * s₁ * s₀) * s₀) + 2 = cs.length (s₀ * s₁ * s₀) ∧
      cs.BruhatLT (s₀ * (s₀ * s₁ * s₀) * s₀) (s₀ * s₁ * s₀) := by
  intro cs s₀ s₁ θ
  have hred01 : cs.IsReduced [0, 1] := permCoxeterSystem_three_isReduced_zero_one
  have hred10 : cs.IsReduced [1, 0] := permCoxeterSystem_three_isReduced_one_zero
  have hred010 : cs.IsReduced [0, 1, 0] := permCoxeterSystem_three_isReduced_zero_one_zero
  have hprod01 : cs.wordProd [0, 1] = s₀ * s₁ := by simp [wordProd, s₀, s₁]
  have hprod10 : cs.wordProd [1, 0] = s₁ * s₀ := by simp [wordProd, s₀, s₁]
  have hprod010 : cs.wordProd [0, 1, 0] = s₀ * s₁ * s₀ := by simp [wordProd, s₀, s₁, mul_assoc]
  have hlen01 : cs.length (s₀ * s₁) = 2 := by rw [← hprod01, hred01.eq]; rfl
  have hlen10 : cs.length (s₁ * s₀) = 2 := by rw [← hprod10, hred10.eq]; rfl
  have hlen010 : cs.length (s₀ * s₁ * s₀) = 3 := by rw [← hprod010, hred010.eq]; rfl
  have hell : cs.IsTwistedElliptic θ (s₀ * s₁) := by
    rw [cs.isTwistedElliptic_iff_twistedSupport_eq_univ, cs.twistedSupport_refl]
    ext i
    rw [← hprod01, cs.mem_support_iff_of_isReduced hred01]
    fin_cases i <;> simp
  have hnot_ell : ¬ cs.IsTwistedElliptic θ s₀ := by
    rw [cs.isTwistedElliptic_iff_twistedSupport_eq_univ, cs.twistedSupport_refl, cs.support_simple]
    intro h
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ 1
    revert h1
    decide
  have hconj01 : s₀ * (s₀ * s₁) * s₀ = s₁ * s₀ := by
    rw [← mul_assoc s₀ s₀ s₁, cs.simple_mul_simple_self, one_mul]
  have hne : s₀ * s₁ ≠ s₁ * s₀ := by
    intro hcomm
    have hsq : (s₀ * s₁) ^ 2 = 1 := by
      calc
        (s₀ * s₁) ^ 2 = (s₀ * s₁) * (s₀ * s₁) := sq _
        _ = (s₀ * s₁) * (s₁ * s₀) := by rw [hcomm]
        _ = 1 := by
          rw [mul_assoc s₀ s₁, ← mul_assoc s₁ s₁, cs.simple_mul_simple_self, one_mul,
            cs.simple_mul_simple_self]
    have hdvd : orderOf (s₀ * s₁) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rw [cs.orderOf_simple_mul_simple 0 1] at hdvd
    have hm : CoxeterMatrix.A 2 0 1 = 3 := by decide
    rw [hm] at hdvd
    revert hdvd
    decide
  have hcyc : cs.TwistedCyclicShift θ (s₀ * s₁) (s₁ * s₀) :=
    Relation.ReflTransGen.single ⟨0, hconj01.symm, by rw [hlen10, hlen01]⟩
  have hconj010 : s₀ * (s₀ * s₁ * s₀) * s₀ = s₁ := by
    calc
      s₀ * (s₀ * s₁ * s₀) * s₀ = (s₀ * s₀) * s₁ * (s₀ * s₀) := by simp only [mul_assoc]
      _ = s₁ := by rw [cs.simple_mul_simple_self, one_mul, mul_one]
  have hdrop : cs.length (s₀ * (s₀ * s₁ * s₀) * s₀) + 2 = cs.length (s₀ * s₁ * s₀) := by
    rw [hconj010, hlen010, cs.length_simple]
  have hbru : cs.BruhatLT (s₀ * (s₀ * s₁ * s₀) * s₀) (s₀ * s₁ * s₀) :=
    cs.bruhatLT_simple_mul_mul_simple_iff.mpr hdrop
  exact ⟨inferInstance, hell, hnot_ell, hconj01, hne, hcyc, hconj010, hdrop, hbru⟩

end CoxeterSystem

namespace AlgebraicGeometry.Parahoric

/-- Every permutation in `Multiplicative (ZMod 2)` via `aTwoDiagramAct` is a diagram automorphism
of `CoxeterMatrix.infiniteDihedral`. -/
theorem isDiagramAutomorphism_infiniteDihedral_aTwoDiagramAct (ω : Multiplicative (ZMod 2)) :
    CoxeterMatrix.infiniteDihedral.IsDiagramAutomorphism (aTwoDiagramAct ω) := by
  intro i j
  simp only [CoxeterMatrix.infiniteDihedral_apply, Equiv.apply_eq_iff_eq]

private lemma infiniteDihedral_simple_mul_pow_length (n : ℕ) :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    cs.length ((cs.simple 0 * cs.simple 1) ^ n) = 2 * n := by
  intro cs
  have hred : cs.IsReduced (CoxeterSystem.alternatingWord (0 : Fin 2) 1 (2 * n)) :=
    cs.isReduced_alternatingWord (.inr CoxeterMatrix.infiniteDihedral_zero_one)
  have hprod : cs.wordProd (CoxeterSystem.alternatingWord (0 : Fin 2) 1 (2 * n)) =
      (cs.simple 0 * cs.simple 1) ^ n := by
    rw [cs.prod_alternatingWord_eq_mul_pow]
    simp
  rw [← hprod, hred.eq, CoxeterSystem.length_alternatingWord]

private lemma infiniteDihedral_inl_simple_mul_inr_pow_length (n : ℕ) :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let hα := isDiagramAutomorphism_infiniteDihedral_aTwoDiagramAct
    let ω₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let w : CoxeterMatrix.infiniteDihedral.Group ⋊[diagramAutHom cs aTwoDiagramAct hα]
        Multiplicative (ZMod 2) :=
      SemidirectProduct.inl (cs.simple 0) * SemidirectProduct.inr ω₁
    extendedLength cs aTwoDiagramAct hα (w ^ n) = n := by
  intro cs hα ω₁ w
  have hω₁_sq : ω₁ ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [ω₁, toAdd_pow, toAdd_ofAdd, toAdd_one]
    decide
  have hrev0 : Fin.revPerm (0 : Fin 2) = 1 := by decide
  have haut : diagramAutHom cs aTwoDiagramAct hα ω₁ (cs.simple 0) = cs.simple 1 := by
    rw [diagramAutHom_simple, aTwoDiagramAct_ofAdd_one, hrev0]
  have hpow2 : w ^ 2 = SemidirectProduct.inl (cs.simple 0 * cs.simple 1) := by
    rw [sq]
    ext
    · simp only [w, SemidirectProduct.mul_left, SemidirectProduct.right_inl,
        SemidirectProduct.left_inr, map_one, mul_one,
        SemidirectProduct.mul_right, SemidirectProduct.right_inr, one_mul, haut,
        SemidirectProduct.left_inl]
    · simp only [w, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, one_mul, SemidirectProduct.right_inl]
      rw [← sq, hω₁_sq]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have heven : w ^ (2 * k) = SemidirectProduct.inl ((cs.simple 0 * cs.simple 1) ^ k) := by
      rw [pow_mul, hpow2, ← map_pow]
    rw [heven, extendedLength_inl, infiniteDihedral_simple_mul_pow_length]
  · have hodd : w ^ (2 * k + 1) =
        SemidirectProduct.inl ((cs.simple 0 * cs.simple 1) ^ k * cs.simple 0) *
          SemidirectProduct.inr ω₁ := by
      rw [pow_add, pow_one, pow_mul, hpow2, ← map_pow]
      simp only [w, ← mul_assoc, ← map_mul]
    have hshift : cs.simple 0 * (cs.simple 1 * cs.simple 0) ^ k =
        (cs.simple 0 * cs.simple 1) ^ k * cs.simple 0 := by
      clear hodd
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          cs.simple 0 * (cs.simple 1 * cs.simple 0) ^ (k + 1)
              = (cs.simple 0 * (cs.simple 1 * cs.simple 0) ^ k) * (cs.simple 1 * cs.simple 0) := by
                rw [pow_succ, mul_assoc]
          _ = ((cs.simple 0 * cs.simple 1) ^ k * cs.simple 0) * (cs.simple 1 * cs.simple 0) := by
                rw [ih]
          _ = (cs.simple 0 * cs.simple 1) ^ (k + 1) * cs.simple 0 := by
                rw [pow_succ]
                simp only [mul_assoc]
    have h10 : CoxeterMatrix.infiniteDihedral 1 0 = 0 := by
      simp [CoxeterMatrix.infiniteDihedral_apply]
    have hred : cs.IsReduced (CoxeterSystem.alternatingWord (1 : Fin 2) 0 (2 * k + 1)) :=
      cs.isReduced_alternatingWord (.inr h10)
    have hprod : cs.wordProd (CoxeterSystem.alternatingWord (1 : Fin 2) 0 (2 * k + 1)) =
        (cs.simple 0 * cs.simple 1) ^ k * cs.simple 0 := by
      rw [cs.prod_alternatingWord_eq_mul_pow]
      have hodd' : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [ite_eq_right (fun h ↦ absurd h hodd'), hdiv, hshift]
    rw [hodd, extendedLength_mul_inr, extendedLength_inl, ← hprod, hred.eq,
      CoxeterSystem.length_alternatingWord]

/-- Concrete `[Nontrivial]` witness of positive-length straight and non-straight elements in the
extended infinite dihedral group `CoxeterMatrix.infiniteDihedral.Group ⋊ Multiplicative (ZMod 2)`:
* `inl (s₀ * s₁)` is straight of positive extended length `2`;
* `inl s₀ * inr (ofAdd 1)` has nontrivial `Ω`-component and is straight of positive extended
  length `1`;
* `inl s₀` has extended length `1` yet fails `IsExtendedStraight`. -/
theorem exists_extendedStraight_witness_infiniteDihedral :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let hα := isDiagramAutomorphism_infiniteDihedral_aTwoDiagramAct
    let ω₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let w₁ : CoxeterMatrix.infiniteDihedral.Group ⋊[diagramAutHom cs aTwoDiagramAct hα]
        Multiplicative (ZMod 2) :=
      SemidirectProduct.inl (cs.simple 0 * cs.simple 1)
    let w₂ : CoxeterMatrix.infiniteDihedral.Group ⋊[diagramAutHom cs aTwoDiagramAct hα]
        Multiplicative (ZMod 2) :=
      SemidirectProduct.inl (cs.simple 0) * SemidirectProduct.inr ω₁
    let w₀ : CoxeterMatrix.infiniteDihedral.Group ⋊[diagramAutHom cs aTwoDiagramAct hα]
        Multiplicative (ZMod 2) :=
      SemidirectProduct.inl (cs.simple 0)
    Nontrivial (CoxeterMatrix.infiniteDihedral.Group ⋊[diagramAutHom cs aTwoDiagramAct hα]
        Multiplicative (ZMod 2)) ∧
      extendedLength cs aTwoDiagramAct hα w₁ = 2 ∧
      IsExtendedStraight cs aTwoDiagramAct hα w₁ ∧
      w₂.right ≠ 1 ∧
      extendedLength cs aTwoDiagramAct hα w₂ = 1 ∧
      IsExtendedStraight cs aTwoDiagramAct hα w₂ ∧
      extendedLength cs aTwoDiagramAct hα w₀ = 1 ∧
      ¬ IsExtendedStraight cs aTwoDiagramAct hα w₀ := by
  intro cs hα ω₁ w₁ w₂ w₀
  have hnontriv :
      Nontrivial (CoxeterMatrix.infiniteDihedral.Group ⋊[diagramAutHom cs aTwoDiagramAct hα]
        Multiplicative (ZMod 2)) :=
    ⟨w₀, 1, fun h ↦ cs.simple_ne_one 0 (SemidirectProduct.inl_injective h)⟩
  have hlen1 : extendedLength cs aTwoDiagramAct hα w₁ = 2 := by
    dsimp [w₁]
    rw [extendedLength_inl]
    exact infiniteDihedral_simple_mul_pow_length 1
  have hstr1 : IsExtendedStraight cs aTwoDiagramAct hα w₁ := by
    intro n
    rw [show w₁ ^ n = SemidirectProduct.inl ((cs.simple 0 * cs.simple 1) ^ n) from
      (map_pow SemidirectProduct.inl _ n).symm, extendedLength_inl,
      infiniteDihedral_simple_mul_pow_length n, hlen1, mul_comm]
  have hright2 : w₂.right ≠ 1 := by
    simp only [w₂, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, one_mul]
    intro h
    exact absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hlen2 : extendedLength cs aTwoDiagramAct hα w₂ = 1 := by
    simp [w₂, extendedLength_mul_inr]
  have hstr2 : IsExtendedStraight cs aTwoDiagramAct hα w₂ := by
    intro n
    rw [infiniteDihedral_inl_simple_mul_inr_pow_length n, hlen2, mul_one]
  have hlen0 : extendedLength cs aTwoDiagramAct hα w₀ = 1 := by
    simp [w₀]
  have hnot0 : ¬ IsExtendedStraight cs aTwoDiagramAct hα w₀ := by
    intro h
    have h2 := h 2
    have hsq : w₀ ^ 2 = 1 := by
      rw [show w₀ ^ 2 = SemidirectProduct.inl ((cs.simple 0) ^ 2) from
        (map_pow SemidirectProduct.inl _ 2).symm, cs.simple_sq, map_one]
    rw [hsq, extendedLength_one, hlen0] at h2
    omega
  exact ⟨hnontriv, hlen1, hstr1, hright2, hlen2, hstr2, hlen0, hnot0⟩

end AlgebraicGeometry.Parahoric

end ConcreteWitnesses
