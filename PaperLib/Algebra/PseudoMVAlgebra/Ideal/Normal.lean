module

public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Defs

/-!
# Normal Ideals and Left–Right Coset Characterizations in Pseudo MV-Algebras

This module develops normal ideals (`PseudoMVIdeal.IsNormal`, `PseudoMVAlgebra.normalIdeals`) in
Georgescu–Iorgulescu pseudo MV-algebras (`PseudoMVAlgebra`), establishing their closure under
intersections, homomorphism preimages, kernels, Boolean principal intervals, and commutative
pseudo MV-algebras, proving Georgescu–Iorgulescu's four-way `List.TFAE` characterization in terms
of left and right truncated differences, coset equality $x \oplus I = I \oplus x$, and two-sided
absorptive conjugation, and exhibiting a concrete non-normal ideal in `PseudoMVAlgebra.TwistChang`.

## Main declarations

- `PseudoMVIdeal.IsNormal`, `PseudoMVAlgebra.normalIdeals`: normal ideals
  ($x \odot y^- \in I \iff y^\sim \odot x \in I$ for all $x, y \in M$) and the set
  $\mathcal{N}(M)$ of normal ideals of $M$.
- `PseudoMVIdeal.isNormal_bot`, `PseudoMVIdeal.isNormal_top`, `PseudoMVIdeal.isNormal_sInf`,
  `PseudoMVIdeal.isNormal_iInf`, `PseudoMVIdeal.IsNormal.comap`, `PseudoMVHom.isNormal_ker`,
  `PseudoMVIdeal.isNormal_principal_of_isBooleanElement`, `PseudoMVIdeal.isNormal_of_add_comm`,
  `MVAlgebra.isNormal_idealOrderIsoPseudoMVIdeal`: closure properties and automatic normality on
  Boolean intervals and commutative pseudo MV-algebras / Chang MV-algebras.
- `PseudoMVIdeal.leftCoset`, `PseudoMVIdeal.rightCoset`, `PseudoMVIdeal.isNormal_tfae`:
  4-way `List.TFAE` equivalence between `I.IsNormal`, mutual difference implications, coset
  equality `x + I = I + x` for all `x : M`, and two-sided conjugation absorption
  `pSubR (i + x) x ∈ I ∧ pSubL (x + i) x ∈ I` for all `x : M` and `i ∈ I`.
- `PseudoMVAlgebra.TwistChang.fstLowerIdeal`,
  `PseudoMVAlgebra.TwistChang.not_isNormal_fstLowerIdeal`: concrete non-normal ideal
  $\{(0, a, 0) \mid a \in \mathbb{N}\}$ in the twisted Komori–Chang algebra.
-/

@[expose] public section

section NormalIdealDefsAndClosure

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M]

/-- An ideal `I` of a pseudo MV-algebra `M` is *normal* if
$x \odot y^- \in I \iff y^\sim \odot x \in I$ (`pSubL x y ∈ I ↔ pSubR x y ∈ I`) for all
`x, y : M`. -/
def IsNormal (I : PseudoMVIdeal M) : Prop :=
  ∀ x y : M, PseudoMVAlgebra.pSubL x y ∈ I ↔ PseudoMVAlgebra.pSubR x y ∈ I

/-- Unfolding characterization of `PseudoMVIdeal.IsNormal`. -/
@[simp, grind =]
theorem isNormal_iff (I : PseudoMVIdeal M) :
    I.IsNormal ↔ ∀ x y : M, PseudoMVAlgebra.pSubL x y ∈ I ↔ PseudoMVAlgebra.pSubR x y ∈ I :=
  Iff.rfl

/-- Forward transport for a normal ideal: `pSubL x y ∈ I → pSubR x y ∈ I`. -/
theorem IsNormal.pSubR_mem_of_pSubL_mem {I : PseudoMVIdeal M} (hI : I.IsNormal) {x y : M}
    (h : PseudoMVAlgebra.pSubL x y ∈ I) : PseudoMVAlgebra.pSubR x y ∈ I :=
  (hI x y).mp h

/-- Reverse transport for a normal ideal: `pSubR x y ∈ I → pSubL x y ∈ I`. -/
theorem IsNormal.pSubL_mem_of_pSubR_mem {I : PseudoMVIdeal M} (hI : I.IsNormal) {x y : M}
    (h : PseudoMVAlgebra.pSubR x y ∈ I) : PseudoMVAlgebra.pSubL x y ∈ I :=
  (hI x y).mpr h

/-- `{0}` (`⊥`) is a normal ideal in every pseudo MV-algebra. -/
theorem isNormal_bot : (⊥ : PseudoMVIdeal M).IsNormal := fun x y ↦ by
  rw [mem_bot, mem_bot, PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pSubR_def,
    ← PseudoMVAlgebra.le_iff_pMul_pNegL_eq_zero, ← PseudoMVAlgebra.le_iff_pNegR_pMul_eq_zero]

/-- `M` (`⊤`) is a normal ideal in every pseudo MV-algebra. -/
theorem isNormal_top : (⊤ : PseudoMVIdeal M).IsNormal := fun _ _ ↦
  ⟨fun _ ↦ mem_top _, fun _ ↦ mem_top _⟩

/-- Arbitrary intersection (`sInf`) of normal ideals is normal. -/
theorem isNormal_sInf {s : Set (PseudoMVIdeal M)} (hs : ∀ I ∈ s, I.IsNormal) :
    (sInf s).IsNormal := fun x y ↦ by
  rw [mem_sInf, mem_sInf]
  exact forall₂_congr fun I hI ↦ hs I hI x y

/-- Indexed intersection (`iInf`) of normal ideals is normal. -/
theorem isNormal_iInf {ι : Sort*} {f : ι → PseudoMVIdeal M} (hf : ∀ i, (f i).IsNormal) :
    (⨅ i, f i).IsNormal :=
  isNormal_sInf (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Binary intersection (`⊓`) of normal ideals is normal. -/
theorem IsNormal.inf {I J : PseudoMVIdeal M} (hI : I.IsNormal) (hJ : J.IsNormal) :
    (I ⊓ J).IsNormal := fun x y ↦ by
  rw [mem_inf, mem_inf, hI x y, hJ x y]

/-- Preimage of a normal ideal along a homomorphism `φ : PseudoMVHom M N` is normal. -/
theorem IsNormal.comap {N : Type*} [PseudoMVAlgebra N] (φ : PseudoMVHom M N)
    {J : PseudoMVIdeal N} (hJ : J.IsNormal) : (J.comap φ).IsNormal := fun x y ↦ by
  rw [mem_comap, mem_comap, map_pSubL, map_pSubR]
  exact hJ (φ x) (φ y)

/-- For any Boolean element $e \in \mathcal{B}(M)$, the principal interval ideal
$[0, e] = \langle e \rangle$ is normal. -/
theorem isNormal_principal_of_isBooleanElement {e : M} (he : IsBooleanElement e) :
    (principal e).IsNormal := fun x y ↦ by
  rw [mem_principal_iff_le_of_isBooleanElement he, mem_principal_iff_le_of_isBooleanElement he,
    PseudoMVAlgebra.le_iff_pMul_pNegL_eq_zero, PseudoMVAlgebra.le_iff_pMul_pNegL_eq_zero]
  have hL : PseudoMVAlgebra.pMul (PseudoMVAlgebra.pSubL x y) (pNegL e) =
      PseudoMVAlgebra.pSubL (PseudoMVAlgebra.pMul x (pNegL e)) y := by
    rw [PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pMul_assoc,
      ← he.pNegL.pMul_comm (pNegL y), ← PseudoMVAlgebra.pMul_assoc]
  have hR : PseudoMVAlgebra.pMul (PseudoMVAlgebra.pSubR x y) (pNegL e) =
      PseudoMVAlgebra.pSubR (PseudoMVAlgebra.pMul x (pNegL e)) y := by
    rw [PseudoMVAlgebra.pSubR_def, PseudoMVAlgebra.pSubR_def, PseudoMVAlgebra.pMul_assoc]
  rw [hL, hR, PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pSubR_def,
    ← PseudoMVAlgebra.le_iff_pMul_pNegL_eq_zero, ← PseudoMVAlgebra.le_iff_pNegR_pMul_eq_zero]

/-- In a commutative pseudo MV-algebra, every ideal is normal. -/
theorem isNormal_of_add_comm (hcomm : ∀ a b : M, a + b = b + a) (I : PseudoMVIdeal M) :
    I.IsNormal := by
  have hsym : ∀ z : M, pNegL z = pNegR z := PseudoMVAlgebra.isSymmetricPseudoMV_of_add_comm hcomm
  have hmul : ∀ a b : M, PseudoMVAlgebra.pMul a b = PseudoMVAlgebra.pMul b a :=
    PseudoMVAlgebra.add_comm_iff_pMul_comm.mp hcomm
  intro x y
  rw [PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pSubR_def, hsym y, hmul]

end PseudoMVIdeal

/-- Kernel of every pseudo MV-algebra homomorphism is a normal ideal. -/
theorem PseudoMVHom.isNormal_ker {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (φ : PseudoMVHom M N) : φ.ker.IsNormal :=
  PseudoMVIdeal.isNormal_bot.comap φ

/-- Every ideal of a commutative Chang `MVAlgebra A` is normal when viewed as a
`PseudoMVIdeal`. -/
theorem MVAlgebra.isNormal_idealOrderIsoPseudoMVIdeal {A : Type*} [MVAlgebra A]
    (I : @PseudoMVIdeal A (MVAlgebra.toPseudoMVAlgebra A)) :
    @PseudoMVIdeal.IsNormal A (MVAlgebra.toPseudoMVAlgebra A) I :=
  @PseudoMVIdeal.isNormal_of_add_comm A (MVAlgebra.toPseudoMVAlgebra A) MVAlgebra.mvAdd_comm I

namespace PseudoMVAlgebra

variable {M : Type*} [PseudoMVAlgebra M]

variable (M) in
/-- Set $\mathcal{N}(M)$ of normal ideals of a pseudo MV-algebra `M`. -/
def normalIdeals : Set (PseudoMVIdeal M) :=
  {I : PseudoMVIdeal M | I.IsNormal}

variable (M) in
/-- Definitional equality for the set `normalIdeals M` of normal ideals of `M`. -/
lemma normalIdeals_def : normalIdeals M = {I : PseudoMVIdeal M | I.IsNormal} := rfl

/-- Membership in `normalIdeals M` is equivalent to `I.IsNormal`. -/
@[simp, grind =]
lemma mem_normalIdeals {I : PseudoMVIdeal M} :
    I ∈ normalIdeals M ↔ I.IsNormal := Iff.rfl

variable (M) in
/-- $\mathcal{N}(M)$ is always nonempty (containing `⊥` and `⊤`). -/
theorem normalIdeals_nonempty : (normalIdeals M).Nonempty :=
  ⟨⊥, PseudoMVIdeal.isNormal_bot⟩

end PseudoMVAlgebra

end NormalIdealDefsAndClosure

section NormalIdealCharacterizations

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M]

/-- Left additive coset $x \oplus I := \{x \oplus i \mid i \in I\}$ of an ideal `I`. -/
def leftCoset (x : M) (I : PseudoMVIdeal M) : Set M :=
  (x + ·) '' (I : Set M)

/-- Right additive coset $I \oplus x := \{j \oplus x \mid j \in I\}$ of an ideal `I`. -/
def rightCoset (I : PseudoMVIdeal M) (x : M) : Set M :=
  (· + x) '' (I : Set M)

/-- Membership characterization for the left additive coset `leftCoset x I`. -/
@[simp, grind =]
lemma mem_leftCoset {x z : M} {I : PseudoMVIdeal M} :
    z ∈ leftCoset x I ↔ ∃ i ∈ I, x + i = z := Iff.rfl

/-- Membership characterization for the right additive coset `rightCoset I x`. -/
@[simp, grind =]
lemma mem_rightCoset {x z : M} {I : PseudoMVIdeal M} :
    z ∈ rightCoset I x ↔ ∃ j ∈ I, j + x = z := Iff.rfl

/-- Definitional equality for the left additive coset `leftCoset x I`. -/
lemma leftCoset_def (x : M) (I : PseudoMVIdeal M) :
    leftCoset x I = (x + ·) '' (I : Set M) := rfl

/-- Definitional equality for the right additive coset `rightCoset I x`. -/
lemma rightCoset_def (I : PseudoMVIdeal M) (x : M) :
    rightCoset I x = (· + x) '' (I : Set M) := rfl

private lemma pSubR_add_left_le (x i : M) :
    PseudoMVAlgebra.pSubR (x + i) x ≤ i := by
  rw [PseudoMVAlgebra.pSubR_def, PseudoMVAlgebra.pMul_le_iff_le_pImpL,
    PseudoMVAlgebra.pImpL_def, PseudoMVAlgebra.pNegL_pNegR_eq]

private lemma pSubL_add_right_le (x i : M) :
    PseudoMVAlgebra.pSubL (i + x) x ≤ i := by
  rw [PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pMul_le_iff_le_pImpR,
    PseudoMVAlgebra.pImpR_def, PseudoMVAlgebra.pNegR_pNegL_eq]

/-- Coset-equality characterization of `IsNormal`: `I.IsNormal` iff
`leftCoset x I = rightCoset I x` ($x \oplus I = I \oplus x$) for every `x : M`. -/
theorem isNormal_iff_leftCoset_eq_rightCoset (I : PseudoMVIdeal M) :
    I.IsNormal ↔ ∀ x : M, leftCoset x I = rightCoset I x := by
  refine ⟨fun hI x ↦ Set.ext fun z ↦ ⟨?_, ?_⟩, fun hcoset x y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi, rfl⟩
    have hR : PseudoMVAlgebra.pSubR (x + i) x ∈ I := I.mem_of_le (pSubR_add_left_le x i) hi
    have hL : PseudoMVAlgebra.pSubL (x + i) x ∈ I := hI.pSubL_mem_of_pSubR_mem hR
    exact ⟨PseudoMVAlgebra.pSubL (x + i) x, hL,
      PseudoMVAlgebra.pMul_pNegL_add_of_le (PseudoMVAlgebra.le_add_right x i)⟩
  · rintro ⟨j, hj, rfl⟩
    have hL : PseudoMVAlgebra.pSubL (j + x) x ∈ I := I.mem_of_le (pSubL_add_right_le x j) hj
    have hR : PseudoMVAlgebra.pSubR (j + x) x ∈ I := hI.pSubR_mem_of_pSubL_mem hL
    exact ⟨PseudoMVAlgebra.pSubR (j + x) x, hR,
      PseudoMVAlgebra.add_pMul_pNegR_of_le (PseudoMVAlgebra.le_add_left j x)⟩
  · intro hL
    have hmem : PseudoMVAlgebra.pSubL x y + y ∈ leftCoset y I := by
      rw [hcoset y]
      exact ⟨PseudoMVAlgebra.pSubL x y, hL, rfl⟩
    obtain ⟨i, hi, heq⟩ := hmem
    have hle : PseudoMVAlgebra.pSubR x y ≤ i := by
      calc PseudoMVAlgebra.pSubR x y
          ≤ PseudoMVAlgebra.pSubR (x ⊔ y) y :=
            PseudoMVAlgebra.pMul_mono le_rfl le_sup_left
        _ = PseudoMVAlgebra.pSubR (PseudoMVAlgebra.pSubL x y + y) y := by
            rw [PseudoMVAlgebra.sup_eq_pMul_pNegL_add, PseudoMVAlgebra.pSubL_def]
        _ = PseudoMVAlgebra.pSubR (y + i) y := by rw [← heq]
        _ ≤ i := pSubR_add_left_le y i
    exact I.mem_of_le hle hi
  · intro hR
    have hmem : y + PseudoMVAlgebra.pSubR x y ∈ rightCoset I y := by
      rw [← hcoset y]
      exact ⟨PseudoMVAlgebra.pSubR x y, hR, rfl⟩
    obtain ⟨j, hj, heq⟩ := hmem
    have hle : PseudoMVAlgebra.pSubL x y ≤ j := by
      calc PseudoMVAlgebra.pSubL x y
          ≤ PseudoMVAlgebra.pSubL (y ⊔ x) y :=
            PseudoMVAlgebra.pMul_mono le_sup_right le_rfl
        _ = PseudoMVAlgebra.pSubL (y + PseudoMVAlgebra.pSubR x y) y := by
            rw [PseudoMVAlgebra.sup_eq_add_pMul_pNegR, PseudoMVAlgebra.pSubR_def]
        _ = PseudoMVAlgebra.pSubL (j + y) y := by rw [← heq]
        _ ≤ j := pSubL_add_right_le y j
    exact I.mem_of_le hle hj

/-- Absorptive-conjugation characterization of `IsNormal`: `I.IsNormal` iff
`pSubR (i + x) x ∈ I` and `pSubL (x + i) x ∈ I` for all `x : M` and `i ∈ I`. -/
theorem isNormal_iff_pSubR_add_and_pSubL_add_mem (I : PseudoMVIdeal M) :
    I.IsNormal ↔
      ∀ x : M, ∀ i ∈ I,
        PseudoMVAlgebra.pSubR (i + x) x ∈ I ∧ PseudoMVAlgebra.pSubL (x + i) x ∈ I := by
  refine ⟨fun hI x i hi ↦ ?_, fun hconj x y ↦ ⟨?_, ?_⟩⟩
  · exact ⟨hI.pSubR_mem_of_pSubL_mem (I.mem_of_le (pSubL_add_right_le x i) hi),
           hI.pSubL_mem_of_pSubR_mem (I.mem_of_le (pSubR_add_left_le x i) hi)⟩
  · intro hL
    have hle : PseudoMVAlgebra.pSubR x y ≤
        PseudoMVAlgebra.pSubR (PseudoMVAlgebra.pSubL x y + y) y := by
      rw [PseudoMVAlgebra.pSubL_def, ← PseudoMVAlgebra.sup_eq_pMul_pNegL_add]
      exact PseudoMVAlgebra.pMul_mono le_rfl le_sup_left
    exact I.mem_of_le hle (hconj y _ hL).1
  · intro hR
    have hle : PseudoMVAlgebra.pSubL x y ≤
        PseudoMVAlgebra.pSubL (y + PseudoMVAlgebra.pSubR x y) y := by
      rw [PseudoMVAlgebra.pSubR_def, ← PseudoMVAlgebra.sup_eq_add_pMul_pNegR]
      exact PseudoMVAlgebra.pMul_mono le_sup_right le_rfl
    exact I.mem_of_le hle (hconj y _ hR).2

/-- **Four-Way Characterization of Normal Ideals**: for any ideal `I` of `M`, the following four
conditions are pairwise equivalent:
1. `I.IsNormal` (`∀ x y : M, pSubL x y ∈ I ↔ pSubR x y ∈ I`);
2. `(∀ x y : M, pSubL x y ∈ I → pSubR x y ∈ I) ∧ (∀ x y : M, pSubR x y ∈ I → pSubL x y ∈ I)`;
3. `∀ x : M, leftCoset x I = rightCoset I x` ($x \oplus I = I \oplus x$);
4. `∀ x : M, ∀ i ∈ I, pSubR (i + x) x ∈ I ∧ pSubL (x + i) x ∈ I`. -/
theorem isNormal_tfae (I : PseudoMVIdeal M) :
    List.TFAE
      [I.IsNormal,
       (∀ x y : M, PseudoMVAlgebra.pSubL x y ∈ I → PseudoMVAlgebra.pSubR x y ∈ I) ∧
         (∀ x y : M, PseudoMVAlgebra.pSubR x y ∈ I → PseudoMVAlgebra.pSubL x y ∈ I),
       ∀ x : M, leftCoset x I = rightCoset I x,
       ∀ x : M, ∀ i ∈ I,
         PseudoMVAlgebra.pSubR (i + x) x ∈ I ∧ PseudoMVAlgebra.pSubL (x + i) x ∈ I] := by
  tfae_have 1 ↔ 2 := by
    rw [isNormal_iff]
    exact ⟨fun h ↦ ⟨fun x y ↦ (h x y).mp, fun x y ↦ (h x y).mpr⟩,
           fun ⟨h₁, h₂⟩ x y ↦ ⟨h₁ x y, h₂ x y⟩⟩
  tfae_have 1 ↔ 3 := I.isNormal_iff_leftCoset_eq_rightCoset
  tfae_have 1 ↔ 4 := I.isNormal_iff_pSubR_add_and_pSubL_add_mem
  tfae_finish

end PseudoMVIdeal

end NormalIdealCharacterizations

section NonNormalIdealWitness

namespace PseudoMVAlgebra.TwistChang

/-- First-coordinate lower ideal $\{(0, a, 0) \mid a \in \mathbb{N}\}$ in `TwistChang`. -/
def fstLowerIdeal : PseudoMVIdeal TwistChang where
  carrier := {x : TwistChang | ∃ a : ℕ, x = lower a 0}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨c, rfl⟩; exact ⟨a + c, rfl⟩
  mem_of_le' := by
    rintro x y hyx ⟨a, rfl⟩
    cases y with
    | lower c d =>
      rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, pNegL_lower, upper_add_lower, ← one_eq] at hyx
      have hd : d - 0 = 0 := congr_arg (fun z ↦ match z with | upper x _ => x | lower _ _ => 0) hyx
      have hd0 : d = 0 := by omega
      exact ⟨c, hd0 ▸ rfl⟩
    | upper c d =>
      rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, pNegL_upper, lower_add_lower, ← one_eq] at hyx
      cases hyx

/-- Membership characterization for `TwistChang.fstLowerIdeal`. -/
@[simp, grind =]
lemma mem_fstLowerIdeal {x : TwistChang} :
    x ∈ fstLowerIdeal ↔ ∃ a : ℕ, x = lower a 0 := Iff.rfl

/-- Definitional equality for the underlying carrier of `TwistChang.fstLowerIdeal`. -/
lemma fstLowerIdeal_def :
    (fstLowerIdeal : Set TwistChang) = {x : TwistChang | ∃ a : ℕ, x = lower a 0} := rfl

/-- In the twisted Komori–Chang algebra, the ideal $\{(0, a, 0) \mid a \in \mathbb{N}\}$ is NOT
normal: for `x = upper 0 1` ($(1, 0, -1)$) and `y = upper 1 1` ($(1, -1, -1)$),
`pSubL x y = lower 1 0 ∈ fstLowerIdeal` whereas `pSubR x y = lower 0 1 ∉ fstLowerIdeal`. -/
theorem not_isNormal_fstLowerIdeal : ¬ fstLowerIdeal.IsNormal := by
  intro hnorm
  have hL : PseudoMVAlgebra.pSubL (upper 0 1) (upper 1 1) ∈ fstLowerIdeal := by
    rw [PseudoMVAlgebra.pSubL_def, pNegL_upper, PseudoMVAlgebra.pMul_def,
      pNegL_lower, pNegL_upper, upper_add_lower, pNegR_upper]
    exact ⟨1, rfl⟩
  have hR : PseudoMVAlgebra.pSubR (upper 0 1) (upper 1 1) ∈ fstLowerIdeal :=
    hnorm.pSubR_mem_of_pSubL_mem hL
  rw [PseudoMVAlgebra.pSubR_def, pNegR_upper, PseudoMVAlgebra.pMul_def,
    pNegL_upper, pNegL_lower, lower_add_upper, pNegR_upper, mem_fstLowerIdeal] at hR
  obtain ⟨a, ha⟩ := hR
  cases ha

end PseudoMVAlgebra.TwistChang

end NonNormalIdealWitness
