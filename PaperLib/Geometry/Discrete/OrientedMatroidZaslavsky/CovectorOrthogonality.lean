module

public import PaperLib.Combinatorics.Matroid.CovectorComplex.Basic
public import PaperLib.Combinatorics.OrientedMatroid.SignedCircuit
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Init
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Oriented Matroid Covectors, Strong Elimination, and Circuit–Covector Orthogonality

Formalizes BLSWZ covector systems and signed circuit–covector orthogonality under standard Lean
axioms over canonical `Mathlib` and `PaperLib` carriers:
(1) BLSWZ covector axiomatization (`IsOrientedMatroidCovectorSystem`), reorientation invariance,
and realizable subspace covectors (`subspaceCovectors`);
(2) signed orthogonality (`SignedOrthogonal`, `SignedSetOrthogonal`), orthogonal covector
systems (`orthogonalCovectors`), signed cocircuits (`IsSignedCocircuit`), strong circuit
elimination (`signedMatroid_strong_circuit_elim`), Minty coloring and Minty/Farkas signed
dichotomy (`signedMatroid_minty_farkas_dichotomy`), matrix kernel/row-space orthogonality
(`matrix_ker_rowSpan_orthogonal`), and the circuit–covector orthogonality theorem
(`orientedMatroid_circuitCovector_orthogonality`);
(3) concrete positive (`Fin 3`) and negative sharpness (`Fin 2`) witnesses.
-/

public section

namespace Combinatorics.ZaslavskyWhitneyEdmonds

open Matrix
open PaperLib (CovectorComplex)

/-! ### 1. Covector Axiomatization and Realizable Subspace Covectors -/

section CovectorSystem

variable {E : Type*}

private lemma foldr_comp_prop {P : (E → SignType) → Prop} (h0 : P 0)
    (hc : ∀ A B, P A → P B → P (CovectorComplex.comp A B)) :
    ∀ xs : List (E → SignType), (∀ Z ∈ xs, P Z) → P (xs.foldr CovectorComplex.comp 0)
  | [], _ => h0
  | hd :: tl, hxs =>
    hc hd _ (hxs hd (by simp)) (foldr_comp_prop h0 hc tl fun Z hZ ↦ hxs Z (by simp [hZ]))

/-- A family `L : Set (E → SignType)` is an **oriented matroid covector system** if it satisfies
the four BLSWZ covector axioms: `0 ∈ L`, sign symmetry, composition, and strong elimination. -/
def IsOrientedMatroidCovectorSystem (L : Set (E → SignType)) : Prop :=
  (0 : E → SignType) ∈ L ∧ (∀ X ∈ L, -X ∈ L) ∧ (∀ X ∈ L, ∀ Y ∈ L, CovectorComplex.comp X Y ∈ L) ∧
    (∀ X ∈ L, ∀ Y ∈ L, ∀ e ∈ CovectorComplex.separator X Y, ∃ Z ∈ L, Z e = 0 ∧
      ∀ f, f ∉ CovectorComplex.separator X Y → Z f = CovectorComplex.comp X Y f)

theorem isOrientedMatroidCovectorSystem_def (L : Set (E → SignType)) :
    IsOrientedMatroidCovectorSystem L = ((0 : E → SignType) ∈ L ∧ (∀ X ∈ L, -X ∈ L) ∧
      (∀ X ∈ L, ∀ Y ∈ L, CovectorComplex.comp X Y ∈ L) ∧
      (∀ X ∈ L, ∀ Y ∈ L, ∀ e ∈ CovectorComplex.separator X Y, ∃ Z ∈ L, Z e = 0 ∧
        ∀ f, f ∉ CovectorComplex.separator X Y → Z f = CovectorComplex.comp X Y f)) := by rfl

theorem isOrientedMatroidCovectorSystem_iff (L : Set (E → SignType)) :
    IsOrientedMatroidCovectorSystem L ↔ (0 : E → SignType) ∈ L ∧ (∀ X ∈ L, -X ∈ L) ∧
      (∀ X ∈ L, ∀ Y ∈ L, CovectorComplex.comp X Y ∈ L) ∧
      CovectorComplex.HasStrongElimination L := by rfl

theorem IsOrientedMatroidCovectorSystem.zero_mem {L : Set (E → SignType)}
    (hL : IsOrientedMatroidCovectorSystem L) : (0 : E → SignType) ∈ L := hL.1

theorem IsOrientedMatroidCovectorSystem.neg_mem {L : Set (E → SignType)}
    (hL : IsOrientedMatroidCovectorSystem L) {X : E → SignType} (hX : X ∈ L) : -X ∈ L := hL.2.1 X hX

theorem IsOrientedMatroidCovectorSystem.comp_mem {L : Set (E → SignType)}
    (hL : IsOrientedMatroidCovectorSystem L) {X Y : E → SignType} (hX : X ∈ L) (hY : Y ∈ L) :
    CovectorComplex.comp X Y ∈ L := hL.2.2.1 X hX Y hY

theorem IsOrientedMatroidCovectorSystem.hasFaceSymmetry {L : Set (E → SignType)}
    (hL : IsOrientedMatroidCovectorSystem L) : CovectorComplex.HasFaceSymmetry L :=
  fun _ hX _ hY ↦ hL.comp_mem hX (hL.neg_mem hY)

theorem IsOrientedMatroidCovectorSystem.strongElimination {L : Set (E → SignType)}
    (hL : IsOrientedMatroidCovectorSystem L) : CovectorComplex.HasStrongElimination L := hL.2.2.2

theorem IsOrientedMatroidCovectorSystem.foldr_comp_mem {L : Set (E → SignType)}
    (hL : IsOrientedMatroidCovectorSystem L) :
    ∀ xs : List (E → SignType), (∀ X ∈ xs, X ∈ L) → xs.foldr CovectorComplex.comp 0 ∈ L :=
  foldr_comp_prop hL.zero_mem fun _ _ hA hB ↦ hL.comp_mem hA hB

/-- Package an oriented matroid covector system `L` as a `CovectorComplex E`. -/
def IsOrientedMatroidCovectorSystem.toCovectorComplex {L : Set (E → SignType)}
    (hL : IsOrientedMatroidCovectorSystem L) : CovectorComplex E where
  covectors := L; faceSymmetry := hL.hasFaceSymmetry; strongElimination := hL.strongElimination

theorem toCovectorComplex_def {L : Set (E → SignType)}
    (hL : IsOrientedMatroidCovectorSystem L) :
    hL.toCovectorComplex = ⟨L, hL.hasFaceSymmetry, hL.strongElimination⟩ := by rfl

@[simp] theorem toCovectorComplex_covectors {L : Set (E → SignType)}
    (hL : IsOrientedMatroidCovectorSystem L) : hL.toCovectorComplex.covectors = L := by rfl

theorem isOrientedMatroidCovectorSystem_iff_covectorComplex (L : Set (E → SignType)) :
    IsOrientedMatroidCovectorSystem L ↔ CovectorComplex.HasFaceSymmetry L ∧
      CovectorComplex.HasStrongElimination L ∧ (0 : E → SignType) ∈ L :=
  ⟨fun hL ↦ ⟨hL.hasFaceSymmetry, hL.strongElimination, hL.zero_mem⟩,
   fun ⟨hFS, hSE, h0⟩ ↦ ⟨h0, fun _ hX ↦ CovectorComplex.neg_mem_of_zero_mem hFS h0 hX,
     CovectorComplex.hasComposition_of_hasFaceSymmetry hFS, hSE⟩⟩

theorem isOrientedMatroidCovectorSystem_reorient_iff (L : Set (E → SignType))
    {ε : E → SignType} (hε : CovectorComplex.IsFullSupport ε) :
    IsOrientedMatroidCovectorSystem {X | (fun e ↦ ε e * X e) ∈ L} ↔
      IsOrientedMatroidCovectorSystem L := by
  refine ⟨fun hR ↦ ?_, fun hL ↦ ?_⟩
  · let M := hR.toCovectorComplex.reorient ε hε
    have hcov : M.covectors = L := by
      ext X; change (fun e ↦ ε e * (ε e * X e)) ∈ L ↔ X ∈ L; rw [hε.mul_mul_self X]
    exact (isOrientedMatroidCovectorSystem_iff_covectorComplex L).mpr ⟨hcov ▸ M.faceSymmetry,
      hcov ▸ M.strongElimination,
      hcov ▸ (CovectorComplex.isOrientedMatroid_reorient_iff hR.toCovectorComplex
        (ε := ε) (hε := hε)).mpr hR.zero_mem⟩
  · let M := hL.toCovectorComplex.reorient ε hε
    exact (isOrientedMatroidCovectorSystem_iff_covectorComplex _).mpr ⟨M.faceSymmetry,
      M.strongElimination,
      (CovectorComplex.isOrientedMatroid_reorient_iff hL.toCovectorComplex
        (ε := ε) (hε := hε)).mpr
        (show hL.toCovectorComplex.IsOrientedMatroid from hL.zero_mem)⟩

/-- Sign vectors `{fun e ↦ SignType.sign (v e) | v ∈ W}` of a subspace `W : Submodule K (E → K)`. -/
def subspaceCovectors {K : Type*} [Field K] [LinearOrder K] (W : Submodule K (E → K)) :
    Set (E → SignType) := {X | ∃ v ∈ W, (fun e ↦ SignType.sign (v e)) = X}

theorem subspaceCovectors_def {K : Type*} [Field K] [LinearOrder K] (W : Submodule K (E → K)) :
    subspaceCovectors W = {X | ∃ v ∈ W, (fun e ↦ SignType.sign (v e)) = X} := by rfl

@[simp] theorem mem_subspaceCovectors_iff {K : Type*} [Field K] [LinearOrder K]
    (W : Submodule K (E → K)) (X : E → SignType) :
    X ∈ subspaceCovectors W ↔ ∃ v ∈ W, (fun e ↦ SignType.sign (v e)) = X := by rfl

private lemma sign_add_mul_of_lt_abs {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b ε : K} (hε : 0 < ε) (ha : a ≠ 0) (hlt : ε * |b| < |a|) :
    SignType.sign (a + ε * b) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with han | hap
  · have := mul_le_mul_of_nonneg_left (le_abs_self b) hε.le; rw [abs_of_neg han] at hlt
    rw [sign_neg han, sign_neg (by linarith)]
  · have : -(ε * |b|) ≤ ε * b := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le b) hε.le
    rw [abs_of_pos hap] at hlt; rw [sign_pos hap, sign_pos (by linarith)]

private lemma sign_abs_combo_of_opposite {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a c : K} (hac : SignType.sign a = -SignType.sign c) (ha : a ≠ 0) :
    |c| * a + |a| * c = 0 := by
  rcases lt_or_gt_of_ne ha with han | hap
  · have hcp : 0 < c := sign_eq_one_iff.mp (by simpa [sign_neg han] using congrArg Neg.neg hac.symm)
    rw [abs_of_neg han, abs_of_pos hcp]; ring
  · have hcn : c < 0 := sign_eq_neg_one_iff.mp
      (by simpa [sign_pos hap] using congrArg Neg.neg hac.symm)
    rw [abs_of_pos hap, abs_of_neg hcn]; ring

private lemma sign_abs_combo_of_not_sep {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {ae ce a c : K} (hae : ae ≠ 0) (hce : ce ≠ 0)
    (hnot : ¬ (SignType.sign a = -SignType.sign c ∧ SignType.sign a ≠ 0)) :
    SignType.sign (|ce| * a + |ae| * c) =
      if SignType.sign a ≠ 0 then SignType.sign a else SignType.sign c := by
  have haep := abs_pos.mpr hae; have hcep := abs_pos.mpr hce
  by_cases ha0 : a = 0; · subst ha0; simp [sign_mul, sign_pos haep]
  · have hsan : SignType.sign a ≠ 0 := sign_ne_zero.mpr ha0
    simp only [hsan, ne_eq, not_false_eq_true, ↓reduceIte]
    by_cases hc0 : c = 0; · subst hc0; simp [sign_mul, sign_pos hcep]
    · rcases lt_or_gt_of_ne ha0 with han | hap <;> rcases lt_or_gt_of_ne hc0 with hcn | hcp
      · rw [sign_neg han, sign_neg (add_neg (mul_neg_of_pos_of_neg hcep han)
          (mul_neg_of_pos_of_neg haep hcn))]
      · exact False.elim (hnot ⟨by rw [sign_neg han, sign_pos hcp], hsan⟩)
      · exact False.elim (hnot ⟨by rw [sign_pos hap, sign_neg hcn]; decide, hsan⟩)
      · rw [sign_pos hap, sign_pos (add_pos (mul_pos hcep hap) (mul_pos haep hcp))]

/-- **Realizable Covector System**: `subspaceCovectors W` satisfies
`IsOrientedMatroidCovectorSystem` for any subspace `W : Submodule K (E → K)` with `[Finite E]`. -/
theorem subspaceCovectors_isOrientedMatroidCovectorSystem {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Finite E] (W : Submodule K (E → K)) :
    IsOrientedMatroidCovectorSystem (subspaceCovectors W) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  refine ⟨⟨0, W.zero_mem, by ext e; simp⟩,
    fun _ ⟨v, hv, h⟩ ↦ h ▸ ⟨-v, W.neg_mem hv, by ext e; simp [Left.sign_neg]⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    by_cases hE : IsEmpty E; · exact ⟨0, W.zero_mem, funext fun e ↦ hE.elim e⟩
    · have hne : (Finset.univ : Finset E).Nonempty :=
        Finset.univ_nonempty_iff.mpr (not_isEmpty_iff.mp hE)
      let g : E → K := fun e ↦ if u e = 0 then 1 else |u e| / (2 * (|v e| + 1))
      let ε : K := (Finset.univ : Finset E).inf' hne g
      have hε : 0 < ε := by
        obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_inf' hne g
        rw [show ε = (Finset.univ : Finset E).inf' hne g from rfl, he₀]; dsimp [g]
        split_ifs with hu0; exacts [zero_lt_one, div_pos (abs_pos.mpr hu0) (by positivity)]
      refine ⟨u + ε • v, W.add_mem hu (W.smul_mem ε hv), funext fun e ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, CovectorComplex.comp_apply]
      by_cases hu0 : u e = 0; · simp [hu0, sign_mul, sign_pos hε]
      · have hle : ε ≤ |u e| / (2 * (|v e| + 1)) := by
          simpa [g, hu0] using Finset.inf'_le g (Finset.mem_univ e)
        have hlt : ε * |v e| < |u e| := (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt (by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          exact mul_lt_mul_of_pos_left (by linarith [abs_nonneg (v e)]) (abs_pos.mpr hu0))
        rw [sign_add_mul_of_lt_abs hε hu0 hlt]
        simp [sign_ne_zero.mpr hu0]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e he
    rw [CovectorComplex.mem_separator] at he
    have hue : u e ≠ 0 := fun h0 ↦ he.2 (by simp [h0])
    have hve : v e ≠ 0 := fun h0 ↦ he.2 (by simpa [h0] using he.1)
    let w : E → K := |v e| • u + |u e| • v
    refine ⟨fun f ↦ SignType.sign (w f), ⟨w, W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hv), rfl⟩,
      by simp [w, sign_abs_combo_of_opposite he.1 hue], fun f hf ↦ ?_⟩
    rw [CovectorComplex.mem_separator] at hf
    simpa [w, CovectorComplex.comp_apply] using sign_abs_combo_of_not_sep hue hve hf

end CovectorSystem

/-! ### 2. Signed Circuit–Covector Orthogonality and Minty's Dichotomy -/

section Orthogonality

variable {E : Type*}

/-- Two sign vectors `X, Y : E → SignType` are **signed orthogonal** (`SignedOrthogonal X Y`)
when `(∃ e, X e * Y e = 1) ↔ (∃ f, X f * Y f = -1)`. -/
def SignedOrthogonal (X Y : E → SignType) : Prop :=
  (∃ e : E, X e * Y e = 1) ↔ (∃ f : E, X f * Y f = -1)

theorem signedOrthogonal_def (X Y : E → SignType) :
    SignedOrthogonal X Y = ((∃ e : E, X e * Y e = 1) ↔ (∃ f : E, X f * Y f = -1)) := by rfl

theorem signedOrthogonal_iff (X Y : E → SignType) : SignedOrthogonal X Y ↔
    ((∃ e : E, X e * Y e = 1) ∧ (∃ f : E, X f * Y f = -1)) ∨ (∀ e : E, X e * Y e = 0) := by
  rw [signedOrthogonal_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h2, fun _ ↦ h1⟩)
    fun h0 ↦ ⟨fun ⟨e, he⟩ ↦ by simp [h0 e] at he, fun ⟨e, he⟩ ↦ by simp [h0 e] at he⟩⟩
  by_cases hp : ∃ e : E, X e * Y e = 1; · exact Or.inl ⟨hp, h.mp hp⟩
  · exact Or.inr fun e ↦ (SignType.trichotomy (X e * Y e)).elim
      (fun hn ↦ False.elim (hp (h.mpr ⟨e, hn⟩))) (·.elim id fun h1 ↦ False.elim (hp ⟨e, h1⟩))

theorem SignedOrthogonal.symm {X Y : E → SignType} (h : SignedOrthogonal X Y) :
    SignedOrthogonal Y X := by simpa [SignedOrthogonal, mul_comm] using h

theorem signedOrthogonal_comm (X Y : E → SignType) :
    SignedOrthogonal X Y ↔ SignedOrthogonal Y X := ⟨SignedOrthogonal.symm, SignedOrthogonal.symm⟩

@[simp] theorem signedOrthogonal_zero_left (Y : E → SignType) : SignedOrthogonal 0 Y := by
  simp [SignedOrthogonal]

@[simp] theorem signedOrthogonal_zero_right (X : E → SignType) : SignedOrthogonal X 0 := by
  simp [SignedOrthogonal]

@[simp] theorem signedOrthogonal_neg_left (X Y : E → SignType) :
    SignedOrthogonal (-X) Y ↔ SignedOrthogonal X Y := by
  have hneg : ∀ a b : SignType, (-a * b = 1 ↔ a * b = -1) ∧ (-a * b = -1 ↔ a * b = 1) :=
    fun a b ↦ by rcases SignType.trichotomy a with rfl | rfl | rfl <;>
      rcases SignType.trichotomy b with rfl | rfl | rfl <;> decide
  simp only [signedOrthogonal_def, Pi.neg_apply, (hneg _ _).1, (hneg _ _).2]; exact iff_comm

@[simp] theorem signedOrthogonal_neg_right (X Y : E → SignType) :
    SignedOrthogonal X (-Y) ↔ SignedOrthogonal X Y := by
  rw [signedOrthogonal_comm, signedOrthogonal_neg_left, signedOrthogonal_comm]

theorem signedOrthogonal_comp_left {X Y Z : E → SignType}
    (hXZ : SignedOrthogonal X Z) (hYZ : SignedOrthogonal Y Z) :
    SignedOrthogonal (CovectorComplex.comp X Y) Z := by
  have hdir : ∀ {A B : E → SignType}, SignedOrthogonal A Z → SignedOrthogonal B Z →
      (∃ e, CovectorComplex.comp A B e * Z e = 1) →
      (∃ f, CovectorComplex.comp A B f * Z f = -1) := by
    intro A B hAZ hBZ ⟨e, he⟩; by_cases hAe : A e = 0
    · rw [CovectorComplex.comp_apply_of_zero B hAe] at he; obtain ⟨f, hf⟩ := hBZ.mp ⟨e, he⟩
      by_cases hAf : A f = 0; · exact ⟨f, by rw [CovectorComplex.comp_apply_of_zero B hAf, hf]⟩
      · rcases SignType.trichotomy (A f * Z f) with hn | hz | hp
        · exact ⟨f, by rw [CovectorComplex.comp_apply_of_ne_zero B hAf, hn]⟩
        · simp [(mul_eq_zero.mp hz).resolve_left hAf] at hf
        · obtain ⟨g, hg⟩ := hAZ.mp ⟨f, hp⟩
          exact ⟨g, by rw [CovectorComplex.comp_apply_of_ne_zero B (fun h0 ↦ by simp [h0] at hg),
            hg]⟩
    · rw [CovectorComplex.comp_apply_of_ne_zero B hAe] at he; obtain ⟨f, hf⟩ := hAZ.mp ⟨e, he⟩
      exact ⟨f, by rw [CovectorComplex.comp_apply_of_ne_zero B (fun h0 ↦ by simp [h0] at hf), hf]⟩
  refine ⟨hdir hXZ hYZ, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨e, he⟩ := hdir ((signedOrthogonal_neg_left X Z).mpr hXZ)
    ((signedOrthogonal_neg_left Y Z).mpr hYZ)
    ⟨f, by rw [← CovectorComplex.neg_comp, Pi.neg_apply, neg_mul, hf]; decide⟩
  exact ⟨e, by rw [← CovectorComplex.neg_comp, Pi.neg_apply, neg_mul] at he
               rw [← neg_neg (CovectorComplex.comp X Y e * Z e), he]; decide⟩

/-- Convert an `OrientedMatroid.SignedSet E` into a sign vector `E → SignType`. -/
noncomputable def toSignVec (S : OrientedMatroid.SignedSet E) : E → SignType := by
  classical exact fun e ↦ if e ∈ S.pos then 1 else if e ∈ S.neg then -1 else 0

theorem toSignVec_def (S : OrientedMatroid.SignedSet E) [DecidablePred (· ∈ S.pos)]
    [DecidablePred (· ∈ S.neg)] :
    toSignVec S = fun e ↦ if e ∈ S.pos then 1 else if e ∈ S.neg then -1 else 0 := by
  classical ext e; simp only [toSignVec]
  by_cases hp : e ∈ S.pos <;> by_cases hn : e ∈ S.neg <;> simp [hp, hn]

theorem toSignVec_apply_pos {S : OrientedMatroid.SignedSet E} {e : E} (he : e ∈ S.pos) :
    toSignVec S e = 1 := by classical simp [toSignVec, he]

theorem toSignVec_apply_neg {S : OrientedMatroid.SignedSet E} {e : E} (he : e ∈ S.neg) :
    toSignVec S e = -1 := by
  classical simp [toSignVec, OrientedMatroid.SignedSet.notMem_pos_of_mem_neg he, he]

theorem toSignVec_apply_notMem {S : OrientedMatroid.SignedSet E} {e : E} (he : e ∉ S.support) :
    toSignVec S e = 0 := by
  classical simp [toSignVec, show e ∉ S.pos from fun h ↦ he (Or.inl h),
    show e ∉ S.neg from fun h ↦ he (Or.inr h)]

@[simp] theorem toSignVec_neg (S : OrientedMatroid.SignedSet E) :
    toSignVec (-S) = -toSignVec S := by
  ext e; by_cases hp : e ∈ S.pos
  · rw [toSignVec_apply_neg (by simpa using hp), Pi.neg_apply, toSignVec_apply_pos hp]
  · by_cases hn : e ∈ S.neg
    · rw [toSignVec_apply_pos (by simpa using hn), Pi.neg_apply, toSignVec_apply_neg hn]; decide
    · have hnot : e ∉ S.support := fun h ↦ h.elim hp hn
      rw [toSignVec_apply_notMem (by simpa using hnot), Pi.neg_apply,
        toSignVec_apply_notMem hnot, neg_zero]

@[simp] theorem toSignVec_empty :
    toSignVec (OrientedMatroid.SignedSet.empty : OrientedMatroid.SignedSet E) = 0 :=
  funext fun _ ↦ toSignVec_apply_notMem (by simp)

@[simp] theorem toSignVec_support (S : OrientedMatroid.SignedSet E) :
    CovectorComplex.support (toSignVec S) = S.support := by
  ext e; rw [CovectorComplex.mem_support, OrientedMatroid.SignedSet.mem_support_iff]
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne (toSignVec_apply_notMem
    (by simpa [OrientedMatroid.SignedSet.mem_support_iff] using hnot)), ?_⟩
  rintro (hp | hn); · rw [toSignVec_apply_pos hp]; decide
  · rw [toSignVec_apply_neg hn]; decide

@[simp] theorem toSignVec_eq_zero_iff (S : OrientedMatroid.SignedSet E) :
    toSignVec S = 0 ↔ S = OrientedMatroid.SignedSet.empty := by
  rw [← OrientedMatroid.SignedSet.support_eq_empty_iff, ← toSignVec_support,
    Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h e he ↦ (CovectorComplex.mem_support _ _).mp he (congr_fun h e),
    fun h ↦ funext fun e ↦ by_contra fun hne ↦ h e ((CovectorComplex.mem_support _ _).mpr hne)⟩

/-- Two signed sets `C, D : OrientedMatroid.SignedSet E` are **orthogonal**. -/
def SignedSetOrthogonal (C D : OrientedMatroid.SignedSet E) : Prop :=
  ((C.pos ∩ D.pos) ∪ (C.neg ∩ D.neg)).Nonempty ↔ ((C.pos ∩ D.neg) ∪ (C.neg ∩ D.pos)).Nonempty

theorem signedSetOrthogonal_def (C D : OrientedMatroid.SignedSet E) :
    SignedSetOrthogonal C D = (((C.pos ∩ D.pos) ∪ (C.neg ∩ D.neg)).Nonempty ↔
      ((C.pos ∩ D.neg) ∪ (C.neg ∩ D.pos)).Nonempty) := by rfl

private lemma toSignVec_mul_eq_one_iff (C D : OrientedMatroid.SignedSet E) (e : E) :
    toSignVec C e * toSignVec D e = 1 ↔ (e ∈ C.pos ∧ e ∈ D.pos) ∨ (e ∈ C.neg ∧ e ∈ D.neg) := by
  refine ⟨fun he ↦ ?_, fun h ↦ h.elim (fun ⟨hc, hd⟩ ↦ by
      rw [toSignVec_apply_pos hc, toSignVec_apply_pos hd]; rfl)
    fun ⟨hc, hd⟩ ↦ by rw [toSignVec_apply_neg hc, toSignVec_apply_neg hd]; rfl⟩
  by_cases hCp : e ∈ C.pos
  · exact Or.inl ⟨hCp, by_contra fun hDp ↦ by
      by_cases hDn : e ∈ D.neg
      · rw [toSignVec_apply_pos hCp, toSignVec_apply_neg hDn] at he; cases he
      · rw [toSignVec_apply_pos hCp, toSignVec_apply_notMem (fun h ↦ h.elim hDp hDn)] at he
        cases he⟩
  · by_cases hCn : e ∈ C.neg
    · exact Or.inr ⟨hCn, by_contra fun hDn ↦ by
        by_cases hDp : e ∈ D.pos
        · rw [toSignVec_apply_neg hCn, toSignVec_apply_pos hDp] at he; cases he
        · rw [toSignVec_apply_neg hCn, toSignVec_apply_notMem (fun h ↦ h.elim hDp hDn)] at he
          cases he⟩
    · rw [toSignVec_apply_notMem (fun h ↦ h.elim hCp hCn), zero_mul] at he; cases he

theorem signedSetOrthogonal_iff_signedOrthogonal (C D : OrientedMatroid.SignedSet E) :
    SignedSetOrthogonal C D ↔ SignedOrthogonal (toSignVec C) (toSignVec D) := by
  refine iff_congr (exists_congr fun e ↦ (toSignVec_mul_eq_one_iff C D e).symm)
    (exists_congr fun f ↦ ?_)
  have hneg := toSignVec_mul_eq_one_iff C (-D) f; rw [toSignVec_neg, Pi.neg_apply, mul_neg] at hneg
  have heq : (-(toSignVec C f * toSignVec D f) = 1) ↔ (toSignVec C f * toSignVec D f = -1) := by
    rcases SignType.trichotomy (toSignVec C f * toSignVec D f) with h | h | h <;> simp [h]
  exact by simpa [heq] using hneg.symm

/-- The **orthogonal covector set** of a signed-circuit oriented matroid `M`. -/
def orthogonalCovectors (M : OrientedMatroid.SignedMatroid E) : Set (E → SignType) :=
  {X | ∀ C : OrientedMatroid.SignedSet E, M.IsCircuit C → SignedOrthogonal X (toSignVec C)}

theorem orthogonalCovectors_def (M : OrientedMatroid.SignedMatroid E) : orthogonalCovectors M =
    {X | ∀ C : OrientedMatroid.SignedSet E, M.IsCircuit C → SignedOrthogonal X (toSignVec C)} := by
  rfl

@[simp] theorem mem_orthogonalCovectors_iff (M : OrientedMatroid.SignedMatroid E)
    (X : E → SignType) : X ∈ orthogonalCovectors M ↔
      ∀ C : OrientedMatroid.SignedSet E, M.IsCircuit C → SignedOrthogonal X (toSignVec C) := by rfl

/-- Minimal nonzero covector (`MinimalCovector L D`) of a covector system `L`. -/
def MinimalCovector (L : Set (E → SignType)) (D : E → SignType) : Prop := D ∈ L ∧ D ≠ 0 ∧
  ∀ X ∈ L, X ≠ 0 → CovectorComplex.support X ⊆ CovectorComplex.support D →
    CovectorComplex.support X = CovectorComplex.support D

theorem minimalCovector_def (L : Set (E → SignType)) (D : E → SignType) :
    MinimalCovector L D = (D ∈ L ∧ D ≠ 0 ∧ ∀ X ∈ L, X ≠ 0 →
      CovectorComplex.support X ⊆ CovectorComplex.support D →
      CovectorComplex.support X = CovectorComplex.support D) := by rfl

/-- A signed set `D` is a **signed cocircuit** of `M` if `toSignVec D` is minimal nonzero in
`orthogonalCovectors M` and `D.support ⊆ M.E`. -/
def IsSignedCocircuit (M : OrientedMatroid.SignedMatroid E) (D : OrientedMatroid.SignedSet E) :
    Prop := MinimalCovector (orthogonalCovectors M) (toSignVec D) ∧ D.support ⊆ M.E

theorem isSignedCocircuit_def (M : OrientedMatroid.SignedMatroid E)
    (D : OrientedMatroid.SignedSet E) :
    IsSignedCocircuit M D =
      (MinimalCovector (orthogonalCovectors M) (toSignVec D) ∧ D.support ⊆ M.E) := by rfl

theorem isSignedCocircuit_iff_minimal (M : OrientedMatroid.SignedMatroid E)
    (D : OrientedMatroid.SignedSet E) :
    IsSignedCocircuit M D ↔ toSignVec D ∈ orthogonalCovectors M ∧
      D ≠ OrientedMatroid.SignedSet.empty ∧ D.support ⊆ M.E ∧ ∀ X ∈ orthogonalCovectors M,
        X ≠ 0 → CovectorComplex.support X ⊆ D.support → CovectorComplex.support X = D.support := by
  rw [isSignedCocircuit_def, minimalCovector_def, toSignVec_support, ne_eq, toSignVec_eq_zero_iff]
  tauto

/-! #### Strong Circuit Elimination, Minty Coloring, and Orthogonal Covector System -/

private lemma circuit_support_finite {M : OrientedMatroid.SignedMatroid E}
    {C : OrientedMatroid.SignedSet E} (hC : M.IsCircuit C) : C.support.Finite :=
  M.finite_ground.subset (M.subset_ground hC)

private lemma circuit_support_subset_elim {C₁ C₂ C₃ : OrientedMatroid.SignedSet E} {e : E}
    (hp : C₃.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e}) (hn : C₃.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e}) :
    C₃.support ⊆ (C₁.support ∪ C₂.support) \ {e} := fun _ hx ↦ hx.elim
  (fun h ↦ ⟨(hp h).1.elim (fun a ↦ Or.inl (Or.inl a)) (fun a ↦ Or.inr (Or.inl a)), (hp h).2⟩)
  (fun h ↦ ⟨(hn h).1.elim (fun a ↦ Or.inl (Or.inr a)) (fun a ↦ Or.inr (Or.inr a)), (hn h).2⟩)

private lemma toSignVec_ite_neg (s : SignType) (hs : s ≠ 0) (C : OrientedMatroid.SignedSet E) :
    ∀ z : E, toSignVec (if s = 1 then C else -C) z = s * toSignVec C z := fun z ↦ by
  split_ifs with h1
  · rw [h1, one_mul]
  · have hsn : s = -1 := (SignType.trichotomy s).elim id fun h ↦ False.elim (h.elim hs h1)
    rw [hsn, toSignVec_neg, Pi.neg_apply, neg_one_mul]

private lemma elim_bad_aux (M : OrientedMatroid.SignedMatroid E)
    {C₁ C₂ C₃ : OrientedMatroid.SignedSet E} {e f : E}
    (ih : ∀ A B : OrientedMatroid.SignedSet E, ∀ e' f' : E, M.IsCircuit A → M.IsCircuit B →
      (A.support ∪ B.support).ncard < (C₁.support ∪ C₂.support).ncard → e' ∈ A.pos → e' ∈ B.neg →
      f' ∈ A.support \ B.support → ∃ C', M.IsCircuit C' ∧ f' ∈ C'.support ∧
        C'.pos ⊆ (A.pos ∪ B.pos) \ {e'} ∧ C'.neg ⊆ (A.neg ∪ B.neg) \ {e'})
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hC₃ : M.IsCircuit C₃) (he₁ : e ∈ C₁.pos)
    (hf₃ : f ∉ C₃.support) (hp₃ : C₃.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e})
    (hn₃ : C₃.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e}) :
    ∀ k : ℕ, ∀ C : OrientedMatroid.SignedSet E, M.IsCircuit C → f ∈ C.support → e ∉ C.support →
      C.support ⊆ (C₁.support ∪ C₂.support) \ {e} → C.pos \ (C₁.pos ∪ C₂.pos) ⊆ C₃.neg →
      C.neg \ (C₁.neg ∪ C₂.neg) ⊆ C₃.pos →
      ((C.pos \ (C₁.pos ∪ C₂.pos)) ∪ (C.neg \ (C₁.neg ∪ C₂.neg))).ncard = k →
      ∃ C_out : OrientedMatroid.SignedSet E, M.IsCircuit C_out ∧ f ∈ C_out.support ∧
        C_out.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e} ∧ C_out.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e} := by
  intro k
  induction k using Nat.strong_induction_on with | ind k ihk =>
    intro C hC hfC heC hCsub hbadP hbadN hk
    let B : Set E := (C.pos \ (C₁.pos ∪ C₂.pos)) ∪ (C.neg \ (C₁.neg ∪ C₂.neg))
    by_cases hBe : B = ∅
    · refine ⟨C, hC, hfC, fun x hx ↦ ⟨?_, fun hxe ↦ heC (hxe ▸ Or.inl hx)⟩,
        fun x hx ↦ ⟨?_, fun hxe ↦ heC (hxe ▸ Or.inr hx)⟩⟩ <;> exact by_contra fun hn ↦ by
        have hxB : x ∈ B := by first | exact Or.inl ⟨hx, hn⟩ | exact Or.inr ⟨hx, hn⟩
        rw [hBe] at hxB
        exact hxB
    · obtain ⟨h, hhB⟩ := Set.nonempty_iff_ne_empty.mpr hBe
      have hC₃sub := circuit_support_subset_elim hp₃ hn₃
      have hlt : (C.support ∪ C₃.support).ncard < (C₁.support ∪ C₂.support).ncard := by
        have hsub := Set.union_subset hCsub hC₃sub
        exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub.trans Set.sdiff_subset,
          fun heq ↦ (hsub (heq ▸ Or.inl (Or.inl he₁))).2 rfl⟩)
          ((circuit_support_finite hC₁).union (circuit_support_finite hC₂))
      obtain ⟨C', hC', hf', hC'p, hC'n⟩ : ∃ C', M.IsCircuit C' ∧ f ∈ C'.support ∧
          C'.pos ⊆ (C.pos ∪ C₃.pos) \ {h} ∧ C'.neg ⊆ (C.neg ∪ C₃.neg) \ {h} := by
        rcases hhB with hP | hN
        · exact ih C C₃ h f hC hC₃ hlt hP.1 (hbadP hP) ⟨hfC, hf₃⟩
        · obtain ⟨C'', hC'', hf'', hp'', hn''⟩ := ih (-C) (-C₃) h f (M.isCircuit_neg hC)
            (M.isCircuit_neg hC₃) (by simpa using hlt) (by simpa using hN.1)
            (by simpa using hbadN hN) ⟨by simpa using hfC, by simpa using hf₃⟩
          exact ⟨-C'', M.isCircuit_neg hC'', by simpa using hf'',
            fun x hx ↦ by simpa using hn'' hx, fun x hx ↦ by simpa using hp'' hx⟩
      have hC'sub := (circuit_support_subset_elim hC'p hC'n).trans
        (Set.sdiff_subset.trans (Set.union_subset hCsub hC₃sub))
      let B' : Set E := (C'.pos \ (C₁.pos ∪ C₂.pos)) ∪ (C'.neg \ (C₁.neg ∪ C₂.neg))
      have hB'sub : B' ⊆ B \ {h} := fun x hx ↦ hx.elim
        (fun ⟨hp, hn⟩ ↦ ⟨Or.inl ⟨(hC'p hp).1.resolve_right fun h3 ↦ hn (hp₃ h3).1, hn⟩,
          (hC'p hp).2⟩)
        (fun ⟨hn, hnot⟩ ↦ ⟨Or.inr ⟨(hC'n hn).1.resolve_right fun h3 ↦ hnot (hn₃ h3).1, hnot⟩,
          (hC'n hn).2⟩)
      exact ihk B'.ncard (hk ▸ Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨hB'sub.trans Set.sdiff_subset, fun heq ↦ (hB'sub (heq ▸ hhB)).2 rfl⟩)
        ((circuit_support_finite hC).subset (Set.union_subset
          (Set.sdiff_subset.trans C.pos_subset_support)
          (Set.sdiff_subset.trans C.neg_subset_support))))
        C' hC' hf' (fun he' ↦ (hC'sub he').2 rfl) hC'sub
        (fun x ⟨hx, hn⟩ ↦ (hC'p hx).1.elim (fun h1 ↦ hbadP ⟨h1, hn⟩)
          fun h3 ↦ False.elim (hn (hp₃ h3).1))
        (fun x ⟨hx, hn⟩ ↦ (hC'n hx).1.elim (fun h1 ↦ hbadN ⟨h1, hn⟩)
          fun h3 ↦ False.elim (hn (hn₃ h3).1)) rfl

private lemma elim_pivot_aux (M : OrientedMatroid.SignedMatroid E)
    {A B C₃ : OrientedMatroid.SignedSet E} {e f g : E}
    (hA : M.IsCircuit A) (hB : M.IsCircuit B) (hC₃ : M.IsCircuit C₃) (heA : e ∈ A.pos)
    (heB : e ∈ B.neg) (hf₃ : f ∉ C₃.support) (hg₃ : g ∈ C₃.support) (hgA : g ∉ A.support)
    (hgB : g ∈ B.support) (hC₃p : C₃.pos ⊆ (A.pos ∪ B.pos) \ {e})
    (hC₃n : C₃.neg ⊆ (A.neg ∪ B.neg) \ {e})
    (hstepBC : ∀ X Y : OrientedMatroid.SignedSet E, M.IsCircuit X → M.IsCircuit Y →
      (X.support ∪ Y.support).ncard = (B.support ∪ C₃.support).ncard → g ∈ X.pos → g ∈ Y.neg →
      e ∈ X.support \ Y.support → ∃ C₄, M.IsCircuit C₄ ∧ e ∈ C₄.support ∧
        C₄.pos ⊆ (X.pos ∪ Y.pos) \ {g} ∧ C₄.neg ⊆ (X.neg ∪ Y.neg) \ {g})
    (hstepAC : ∀ C₄ : OrientedMatroid.SignedSet E, M.IsCircuit C₄ → e ∈ C₄.neg →
      (A.support ∪ C₄.support).ncard < (A.support ∪ B.support).ncard →
      (∀ x ∈ C₄.pos, x ∈ B.pos ∨ x ∈ C₃.neg) → (∀ x ∈ C₄.neg, x ∈ B.neg ∨ x ∈ C₃.pos) →
      ∃ C₅, M.IsCircuit C₅ ∧ f ∈ C₅.support ∧
        C₅.pos ⊆ (A.pos ∪ C₄.pos) \ {e} ∧ C₅.neg ⊆ (A.neg ∪ C₄.neg) \ {e})
    (ih_bad : ∀ A' B' : OrientedMatroid.SignedSet E, ∀ e' f' : E, M.IsCircuit A' → M.IsCircuit B' →
      (A'.support ∪ B'.support).ncard < (A.support ∪ B.support).ncard → e' ∈ A'.pos → e' ∈ B'.neg →
      f' ∈ A'.support \ B'.support → ∃ C', M.IsCircuit C' ∧ f' ∈ C'.support ∧
        C'.pos ⊆ (A'.pos ∪ B'.pos) \ {e'} ∧ C'.neg ⊆ (A'.neg ∪ B'.neg) \ {e'}) :
    ∃ C_out, M.IsCircuit C_out ∧ f ∈ C_out.support ∧
      C_out.pos ⊆ (A.pos ∪ B.pos) \ {e} ∧ C_out.neg ⊆ (A.neg ∪ B.neg) \ {e} := by
  have hC₃sub := circuit_support_subset_elim hC₃p hC₃n
  have he₃ : e ∉ C₃.support := fun h ↦ (hC₃sub h).2 rfl
  obtain ⟨C₄, hC₄, he₄, hC₄p, hC₄n⟩ : ∃ C₄, M.IsCircuit C₄ ∧ e ∈ C₄.neg ∧
      C₄.pos ⊆ (B.pos ∪ C₃.neg) \ {g} ∧ C₄.neg ⊆ (B.neg ∪ C₃.pos) \ {g} := by
    rcases hg₃ with hgp | hgn
    · obtain ⟨C₄, hC₄, he₄, hp, hn⟩ := hstepBC B (-C₃) hB (M.isCircuit_neg hC₃) (by simp)
        ((hC₃p hgp).1.resolve_left fun h ↦ hgA (Or.inl h)) (by simpa using hgp)
        ⟨Or.inr heB, by simpa using he₃⟩
      exact ⟨C₄, hC₄, he₄.resolve_left fun hep ↦ (hp hep).1.elim
        (fun h ↦ OrientedMatroid.SignedSet.notMem_pos_of_mem_neg heB h)
        fun h ↦ (hC₃n (by simpa using h)).2 rfl,
        fun x hx ↦ by simpa using hp hx, fun x hx ↦ by simpa using hn hx⟩
    · obtain ⟨C₄', hC₄', he₄', hp', hn'⟩ := hstepBC (-B) C₃ (M.isCircuit_neg hB) hC₃ (by simp)
        (by simpa using (hC₃n hgn).1.resolve_left fun h ↦ hgA (Or.inr h)) hgn
        ⟨by simpa using Or.inr heB, he₃⟩
      exact ⟨-C₄', M.isCircuit_neg hC₄', he₄'.resolve_right fun hen ↦ (hn' hen).1.elim
        (fun h ↦ OrientedMatroid.SignedSet.notMem_pos_of_mem_neg heB (by simpa using h))
        fun h ↦ (hC₃n h).2 rfl, fun x hx ↦ by simpa using hn' hx, fun x hx ↦ by simpa using hp' hx⟩
  have hC₄sub : C₄.support ⊆ (A.support ∪ B.support) \ {g} := fun x hx ↦ hx.elim
    (fun hxp ↦ ⟨(hC₄p hxp).1.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ (hC₃sub (Or.inr h)).1),
      (hC₄p hxp).2⟩)
    (fun hxn ↦ ⟨(hC₄n hxn).1.elim (fun h ↦ Or.inr (Or.inr h)) (fun h ↦ (hC₃sub (Or.inl h)).1),
      (hC₄n hxn).2⟩)
  have h14_lt : (A.support ∪ C₄.support).ncard < (A.support ∪ B.support).ncard := by
    have hsub : A.support ∪ C₄.support ⊆ (A.support ∪ B.support) \ {g} :=
      Set.union_subset (fun x hx ↦ ⟨Or.inl hx, fun hxg ↦ hgA (hxg ▸ hx)⟩) hC₄sub
    exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub.trans Set.sdiff_subset,
      fun heq ↦ (hsub (heq ▸ Or.inr hgB)).2 rfl⟩)
      ((circuit_support_finite hA).union (circuit_support_finite hB))
  obtain ⟨C₅, hC₅, hf₅, hC₅p, hC₅n⟩ := hstepAC C₄ hC₄ he₄ h14_lt
    (fun x hx ↦ (hC₄p hx).1) (fun x hx ↦ (hC₄n hx).1)
  have hC₅sub : C₅.support ⊆ (A.support ∪ B.support) \ {e} := fun x hx ↦ hx.elim
    (fun hxp ↦ ⟨(hC₅p hxp).1.elim (fun h ↦ Or.inl (Or.inl h)) fun h4 ↦
      (hC₄p h4).1.elim (fun h ↦ Or.inr (Or.inl h)) fun h3 ↦ (hC₃sub (Or.inr h3)).1, (hC₅p hxp).2⟩)
    (fun hxn ↦ ⟨(hC₅n hxn).1.elim (fun h ↦ Or.inl (Or.inr h)) fun h4 ↦
      (hC₄n h4).1.elim (fun h ↦ Or.inr (Or.inr h)) fun h3 ↦ (hC₃sub (Or.inl h3)).1, (hC₅n hxn).2⟩)
  exact elim_bad_aux M ih_bad hA hB hC₃ heA hf₃ hC₃p hC₃n _ C₅ hC₅ hf₅
    (fun h ↦ (hC₅sub h).2 rfl) hC₅sub
    (fun x ⟨hxp, hn⟩ ↦ (hC₅p hxp).1.elim (fun h ↦ False.elim (hn (Or.inl h)))
      fun h4 ↦ (hC₄p h4).1.resolve_left fun h2 ↦ hn (Or.inr h2))
    (fun x ⟨hxn, hn⟩ ↦ (hC₅n hxn).1.elim (fun h ↦ False.elim (hn (Or.inl h)))
      fun h4 ↦ (hC₄n h4).1.resolve_left fun h2 ↦ hn (Or.inr h2)) rfl

private lemma signedCircuit_strong_elim_diff (M : OrientedMatroid.SignedMatroid E) :
    ∀ n : ℕ, ∀ C₁ C₂ : OrientedMatroid.SignedSet E, ∀ e f : E, M.IsCircuit C₁ → M.IsCircuit C₂ →
      (C₁.support ∪ C₂.support).ncard = n → e ∈ C₁.pos → e ∈ C₂.neg → f ∈ C₁.support \ C₂.support →
      ∃ C₃ : OrientedMatroid.SignedSet E, M.IsCircuit C₃ ∧ f ∈ C₃.support ∧
        C₃.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e} ∧ C₃.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e} := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
    intro C₁ C₂ e f hC₁ hC₂ hcard he₁ he₂ ⟨hf₁, hf₂⟩
    obtain ⟨C₃, hC₃, hC₃p, hC₃n⟩ := M.circuit_elim hC₁ hC₂
      (fun heq ↦ hf₂ (by simpa [heq] using hf₁)) he₁ he₂
    by_cases hf₃ : f ∈ C₃.support
    · exact ⟨C₃, hC₃, hf₃, hC₃p, hC₃n⟩
    · obtain ⟨g, hg₃, hg₁⟩ := Set.not_subset.mp fun hsub ↦
        (M.eq_or_eq_neg_of_subset hC₃ hC₁ hsub).elim
          (fun heq ↦ hf₃ (heq ▸ hf₁)) (fun heq ↦ hf₃ (by simpa [heq] using hf₁))
      have hC₃sub := circuit_support_subset_elim hC₃p hC₃n
      have h32_lt : (C₂.support ∪ C₃.support).ncard < n := by
        have hsub : C₂.support ∪ C₃.support ⊆ (C₁.support ∪ C₂.support) \ {f} :=
          Set.union_subset (fun x hx ↦ ⟨Or.inr hx, fun hxf ↦ hf₂ (hxf ▸ hx)⟩)
            fun x hx ↦ ⟨(hC₃sub hx).1, fun hxf ↦ hf₃ (hxf ▸ hx)⟩
        exact hcard ▸ Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
          ⟨hsub.trans Set.sdiff_subset, fun heq ↦ (hsub (heq ▸ Or.inl hf₁)).2 rfl⟩)
          ((circuit_support_finite hC₁).union (circuit_support_finite hC₂))
      exact elim_pivot_aux M hC₁ hC₂ hC₃ he₁ he₂ hf₃ hg₃ hg₁ ((hC₃sub hg₃).1.resolve_left hg₁)
        hC₃p hC₃n (fun X Y hX hY hc' ↦ ih _ (hc' ▸ h32_lt) X Y g e hX hY rfl)
        (fun C₄ hC₄ he₄ h14 hp4 hn4 ↦ ih _ (hcard ▸ h14) C₁ C₄ e f hC₁ hC₄ rfl he₁ he₄
          ⟨hf₁, fun hf4 ↦ hf4.elim (fun h ↦ (hp4 f h).elim (fun h2 ↦ hf₂ (Or.inl h2))
            fun h3 ↦ hf₃ (Or.inr h3)) (fun h ↦ (hn4 f h).elim (fun h2 ↦ hf₂ (Or.inr h2))
              fun h3 ↦ hf₃ (Or.inl h3))⟩)
        fun A' B' e' f' hA' hB' hlt ↦ ih _ (hcard ▸ hlt) A' B' e' f' hA' hB' rfl

/-- **Strong Circuit Elimination** for any signed-circuit oriented matroid `M`. -/
theorem signedMatroid_strong_circuit_elim {M : OrientedMatroid.SignedMatroid E}
    {C₁ C₂ : OrientedMatroid.SignedSet E} {e f : E}
    (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (he₁ : e ∈ C₁.pos) (he₂ : e ∈ C₂.neg)
    (hf : f ∈ (C₁.pos \ C₂.neg) ∪ (C₁.neg \ C₂.pos)) :
    ∃ C₃ : OrientedMatroid.SignedSet E, M.IsCircuit C₃ ∧ f ∈ C₃.support ∧
      C₃.pos ⊆ (C₁.pos ∪ C₂.pos) \ {e} ∧ C₃.neg ⊆ (C₁.neg ∪ C₂.neg) \ {e} := by
  suffices hstrong : ∀ n : ℕ, ∀ A B : OrientedMatroid.SignedSet E, ∀ u v : E,
      M.IsCircuit A → M.IsCircuit B → (A.support ∪ B.support).ncard = n → u ∈ A.pos → u ∈ B.neg →
      v ∈ (A.pos \ B.neg) ∪ (A.neg \ B.pos) → ∃ C₃, M.IsCircuit C₃ ∧ v ∈ C₃.support ∧
        C₃.pos ⊆ (A.pos ∪ B.pos) \ {u} ∧ C₃.neg ⊆ (A.neg ∪ B.neg) \ {u} from
    hstrong _ C₁ C₂ e f hC₁ hC₂ rfl he₁ he₂ hf
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
    intro A B u v hA hB hcard huA huB hv
    by_cases hvB : v ∉ B.support
    · exact signedCircuit_strong_elim_diff M _ A B u v hA hB rfl huA huB
        ⟨hv.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1), hvB⟩
    · obtain ⟨C₃, hC₃, hC₃p, hC₃n⟩ := M.circuit_elim hA hB
        (fun heq ↦ hv.elim (fun h ↦ h.2 (by simpa [heq] using h.1))
          fun h ↦ h.2 (by simpa [heq] using h.1)) huA huB
      by_cases hv₃ : v ∈ C₃.support
      · exact ⟨C₃, hC₃, hv₃, hC₃p, hC₃n⟩
      · have hvA : v ∈ A.support := hv.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
        obtain ⟨g, hg₃, hgA⟩ := Set.not_subset.mp fun hsub ↦
          (M.eq_or_eq_neg_of_subset hC₃ hA hsub).elim
            (fun heq ↦ hv₃ (heq ▸ hvA)) (fun heq ↦ hv₃ (by simpa [heq] using hvA))
        exact elim_pivot_aux M hA hB hC₃ huA huB hv₃ hg₃ hgA
          (((circuit_support_subset_elim hC₃p hC₃n) hg₃).1.resolve_left hgA) hC₃p hC₃n
          (fun X Y hX hY _ ↦ signedCircuit_strong_elim_diff M _ X Y g u hX hY rfl)
          (fun C₄ hC₄ hu₄ h14 hp4 hn4 ↦ ih _ (hcard ▸ h14) A C₄ u v hA hC₄ rfl huA hu₄
            (hv.elim (fun ⟨hp, hn⟩ ↦ Or.inl ⟨hp, fun h ↦ (hn4 v h).elim hn
              fun h3 ↦ hv₃ (Or.inl h3)⟩) fun ⟨hn, hp⟩ ↦ Or.inr ⟨hn, fun h ↦ (hp4 v h).elim hp
                fun h3 ↦ hv₃ (Or.inr h3)⟩))
          fun A' B' e' f' hA' hB' _ ↦ signedCircuit_strong_elim_diff M _ A' B' e' f' hA' hB' rfl

private lemma exists_orthogonalCovector_sep_closure {M : OrientedMatroid.SignedMatroid E}
    [Finite E] (hME : M.E = Set.univ) {S : Set E} {x₀ : E}
    (hx₀ : x₀ ∉ M.toMatroid.closure S) :
    ∃ D ∈ orthogonalCovectors M, D x₀ = 1 ∧ ∀ e ∈ M.toMatroid.closure S, D e = 0 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hS_ground : S ⊆ M.toMatroid.E := by simp [hME]
  obtain ⟨I₀, hI₀⟩ := M.toMatroid.exists_isBasis S hS_ground
  let F : Set (Set E) :=
    {I | M.toMatroid.Indep I ∧ S ⊆ M.toMatroid.closure I ∧ x₀ ∉ M.toMatroid.closure I}
  obtain ⟨B₁, hB₁_mem, hB₁_max⟩ := (Finset.univ.filter (· ∈ F)).exists_max_image Set.ncard
    ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀.indep,
      hI₀.closure_eq_closure ▸ M.toMatroid.subset_closure S hS_ground,
      by rwa [hI₀.closure_eq_closure]⟩⟩
  obtain ⟨hB₁_ind, hS_sub, hx₀_not⟩ := (Finset.mem_filter.mp hB₁_mem).2
  let H : Set E := M.toMatroid.closure B₁
  have hx₀B₁ : x₀ ∉ B₁ := fun h ↦ hx₀_not (M.toMatroid.mem_closure_of_mem' h (by simp [hME]))
  have hmax : ∀ y ∉ H, x₀ ∈ M.toMatroid.closure (insert y B₁) := fun y hyH ↦ by
    by_contra hy_not
    have hyB₁ : y ∉ B₁ := fun h ↦ hyH (M.toMatroid.mem_closure_of_mem' h (by simp [hME]))
    have hle := hB₁_max (insert y B₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hB₁_ind.insert_indep_iff_of_notMem hyB₁).mpr ⟨by simp [hME], hyH⟩,
      hS_sub.trans (M.toMatroid.closure_subset_closure (Set.subset_insert y B₁)), hy_not⟩)
    rw [Set.ncard_insert_of_notMem hyB₁ (Set.toFinite B₁)] at hle
    omega
  let B := insert x₀ B₁
  have hB_base : M.toMatroid.IsBase B := ((hB₁_ind.insert_indep_iff_of_notMem hx₀B₁).mpr
    ⟨by simp [hME], hx₀_not⟩).isBase_of_ground_subset_closure fun y _ ↦
      if hyH : y ∈ H then M.toMatroid.closure_subset_closure (Set.subset_insert x₀ B₁) hyH
      else M.toMatroid.mem_closure_insert hx₀_not (hmax y hyH)
  let D : E → SignType := fun y ↦
    if y ∈ H then 0 else if y = x₀ then 1 else toSignVec (M.anchoredFundCircuit y B) x₀
  have hDx₀ : D x₀ = 1 := by simp [D, H, hx₀_not]
  have hDH : ∀ y ∈ H, D y = 0 := fun y hy ↦ by simp [D, hy]
  have hD_ne : ∀ {z : E}, z ∉ H → D z ≠ 0 := fun {z} hzH ↦ by
    by_cases hzx : z = x₀
    · subst hzx; rw [hDx₀]; decide
    · have hzB : z ∈ M.E \ B := ⟨by simp [hME], fun h ↦ h.elim hzx
        fun hzB₁ ↦ hzH (M.toMatroid.mem_closure_of_mem' hzB₁ (by simp [hME]))⟩
      have hx₀_supp : x₀ ∈ (M.anchoredFundCircuit z B).support := by
        by_contra hx₀_not_sup
        have hsub : (M.anchoredFundCircuit z B).support ⊆ insert z B₁ := fun w hw ↦
          ((M.anchoredFundCircuit_spec hB_base hzB).2.1 hw).elim Or.inl
            fun h ↦ h.elim (fun hw0 ↦ False.elim (hx₀_not_sup (hw0 ▸ hw))) Or.inr
        exact hzH (by
          change z ∈ M.toMatroid.closure B₁
          rw [Matroid.mem_closure_iff_exists_isCircuit
            (fun hzB₁ ↦ hzH (M.toMatroid.mem_closure_of_mem' hzB₁ (by simp [hME])))]
          exact ⟨_, hsub, (M.anchoredFundCircuit_isCircuit hB_base hzB).toMatroid_isCircuit,
            OrientedMatroid.SignedSet.neg_subset_support _
              (M.mem_neg_anchoredFundCircuit hB_base hzB)⟩)
      rw [show D z = toSignVec (M.anchoredFundCircuit z B) x₀ by simp [D, hzH, hzx]]
      exact (CovectorComplex.mem_support _ _).mp ((toSignVec_support _).symm ▸ hx₀_supp)
  have hD_ortho : ∀ C : OrientedMatroid.SignedSet E,
      M.IsCircuit C → SignedOrthogonal D (toSignVec C) := fun C₀ hC₀ ↦ by
    have hno : ∀ n : ℕ, ∀ C : OrientedMatroid.SignedSet E, M.IsCircuit C →
        (C.support \ B).ncard = n → SignedOrthogonal D (toSignVec C) := by
      intro n
      induction n using Nat.strong_induction_on with | ind n ihn =>
        intro C hC hnC
        by_contra hC_not
        obtain ⟨z₀, hz₀⟩ : ∃ z₀, D z₀ * toSignVec C z₀ = 1 ∨ D z₀ * toSignVec C z₀ = -1 := by
          by_contra! hall
          apply hC_not
          rw [signedOrthogonal_iff]
          refine Or.inr fun z ↦ ?_
          exact (SignType.trichotomy (D z * toSignVec C z)).elim
            (fun hn ↦ False.elim ((hall z).2 hn)) (·.elim id fun hp ↦ False.elim ((hall z).1 hp))
        let Cd := if D z₀ * toSignVec C z₀ = 1 then C else -C
        have hCd : M.IsCircuit Cd := by dsimp [Cd]; split_ifs <;> simp [hC]
        have hnCd : (Cd.support \ B).ncard = n := by
          dsimp [Cd]; split_ifs <;> simpa using hnC
        have hCd_not : ¬ SignedOrthogonal D (toSignVec Cd) := by
          dsimp [Cd]; split_ifs <;> simpa using hC_not
        have hz₀_Cd : D z₀ * toSignVec Cd z₀ = 1 := by
          dsimp [Cd]
          split_ifs with h1
          · exact h1
          · rcases hz₀ with h1' | hn1
            · exact False.elim (h1 h1')
            · rw [toSignVec_neg, Pi.neg_apply, mul_neg, hn1]; decide
        have hCd_pos : ∀ z ∈ Cd.support \ H, D z * toSignVec Cd z = 1 := fun z hz ↦ by
          have hCz := (CovectorComplex.mem_support _ _).mp ((toSignVec_support Cd).symm ▸ hz.1)
          rcases SignType.trichotomy (D z * toSignVec Cd z) with hneg | hzero | hpos
          · exact False.elim (hCd_not ⟨fun _ ↦ ⟨z, hneg⟩, fun _ ↦ ⟨z₀, hz₀_Cd⟩⟩)
          · exact False.elim ((mul_eq_zero.mp hzero).elim (hD_ne hz.2) hCz)
          · exact hpos
        have hnot_only : ∀ {a}, a ∉ H → a ∈ Cd.support → ¬ Cd.support \ {a} ⊆ H :=
          fun haH haC hsub ↦ by
          have hcl := M.toMatroid.closure_subset_closure hsub
            (hCd.toMatroid_isCircuit.mem_closure_sdiff_singleton_of_mem haC)
          rw [M.toMatroid.closure_closure] at hcl
          exact haH hcl
        have hnot_sub_H : ¬ Cd.support \ B ⊆ H := fun hsub ↦ by
          have hsub_H : Cd.support \ H ⊆ {x₀} := fun z ⟨hzC, hzH⟩ ↦
            (by_contra fun hznotB ↦ hzH (hsub ⟨hzC, hznotB⟩) : z ∈ B).elim id
              fun hzB₁ ↦ False.elim (hzH (M.toMatroid.mem_closure_of_mem' hzB₁ (by simp [hME])))
          obtain ⟨z₁, hz₁⟩ : (Cd.support \ H).Nonempty := by
            by_contra! h_emp
            apply hCd_not
            rw [signedOrthogonal_iff]
            refine Or.inr fun z ↦ ?_
            by_cases hzH : z ∈ H
            · rw [hDH z hzH, zero_mul]
            · rw [toSignVec_apply_notMem fun hzCd ↦
                (Set.eq_empty_iff_forall_notMem.mp h_emp z) ⟨hzCd, hzH⟩, mul_zero]
          have hz₁_eq : z₁ = x₀ := hsub_H hz₁
          subst hz₁_eq
          exact hnot_only hz₁.2 hz₁.1 fun w ⟨hwC, hwz⟩ ↦
            by_contra fun hwH ↦ hwz (hsub_H ⟨hwC, hwH⟩)
        obtain ⟨y, ⟨hyC, hyB⟩, hyH⟩ := Set.not_subset.mp hnot_sub_H
        have hy_ne_x₀ : y ≠ x₀ := fun h ↦ hyB (h ▸ Or.inl rfl)
        have hy_mem_ground : y ∈ M.E \ B := ⟨by simp [hME], hyB⟩
        let Cy := M.anchoredFundCircuit y B
        have hCy := M.anchoredFundCircuit_isCircuit hB_base hy_mem_ground
        have hy_neg_Cy : y ∈ Cy.neg := M.mem_neg_anchoredFundCircuit hB_base hy_mem_ground
        have hDy_eq : D y = toSignVec Cy x₀ := by simp [D, hyH, hy_ne_x₀, Cy]
        obtain ⟨x₁, hx₁_mem, hx₁_ne_y⟩ : ∃ x₁ ∈ Cd.support \ H, x₁ ≠ y := by
          by_contra! honly
          exact hnot_only hyH hyC fun w ⟨hwC, hwy⟩ ↦
            by_contra fun hwH ↦ hwy (honly w ⟨hwC, hwH⟩)
        let s := D y
        have hs_ne : s ≠ 0 := hD_ne hyH
        have hs_sq : s * s = 1 := (SignType.trichotomy s).elim (fun h ↦ by rw [h]; rfl)
          (·.elim (fun h0 ↦ False.elim (hs_ne h0)) fun h ↦ by rw [h]; rfl)
        let sCd := if s = 1 then Cd else -Cd
        have hsCd : M.IsCircuit sCd := by dsimp [sCd]; split_ifs <;> simp [hCd]
        have hsCd_vec := toSignVec_ite_neg s hs_ne Cd
        have hy_pos_sCd : y ∈ sCd.pos := by
          have h1 : toSignVec sCd y = 1 := by rw [hsCd_vec y]; exact hCd_pos y ⟨hyC, hyH⟩
          have hy_s : y ∈ sCd.support := by dsimp [sCd]; split_ifs <;> simpa using hyC
          exact hy_s.resolve_right fun hn ↦ by rw [toSignVec_apply_neg hn] at h1; cases h1
        have hx₁_cond : x₁ ∈ (sCd.pos \ Cy.neg) ∪ (sCd.neg \ Cy.pos) := by
          have hx₁_s : x₁ ∈ sCd.support := by dsimp [sCd]; split_ifs <;> simpa using hx₁_mem.1
          by_cases hx₁_x₀ : x₁ = x₀
          · have hs_x₀ : toSignVec sCd x₀ = s := by
              rw [hsCd_vec x₀, show toSignVec Cd x₀ = 1 from by
                simpa [hDx₀] using hCd_pos x₀ ⟨hx₁_x₀ ▸ hx₁_mem.1, hx₀_not⟩, mul_one]
            rcases SignType.trichotomy s with hn | hz | hp
            · refine Or.inr ⟨hx₁_s.resolve_left fun hp' ↦ ?_, fun hp' ↦ ?_⟩
              · rw [toSignVec_apply_pos (hx₁_x₀ ▸ hp'), hn] at hs_x₀; cases hs_x₀
              · have hcy : toSignVec Cy x₀ = -1 := hDy_eq.symm.trans hn
                rw [toSignVec_apply_pos (hx₁_x₀ ▸ hp')] at hcy; cases hcy
            · exact False.elim (hs_ne hz)
            · refine Or.inl ⟨hx₁_s.resolve_right fun hn' ↦ ?_, fun hn' ↦ ?_⟩
              · rw [toSignVec_apply_neg (hx₁_x₀ ▸ hn'), hp] at hs_x₀; cases hs_x₀
              · have hcy : toSignVec Cy x₀ = 1 := hDy_eq.symm.trans hp
                rw [toSignVec_apply_neg (hx₁_x₀ ▸ hn')] at hcy; cases hcy
          · have hx₁_not_Cy : x₁ ∉ Cy.support := fun hx₁_Cy ↦
              ((M.anchoredFundCircuit_spec hB_base hy_mem_ground).2.1 hx₁_Cy).elim
                hx₁_ne_y fun h ↦ h.elim hx₁_x₀
                  fun hB₁ ↦ hx₁_mem.2 (M.toMatroid.mem_closure_of_mem' hB₁ (by simp [hME]))
            exact hx₁_s.elim (fun h ↦ Or.inl ⟨h, fun hn ↦ hx₁_not_Cy (Or.inr hn)⟩)
              fun h ↦ Or.inr ⟨h, fun hp ↦ hx₁_not_Cy (Or.inl hp)⟩
        obtain ⟨C₃', hC₃', hx₁_3', hC₃'p, hC₃'n⟩ :=
          signedMatroid_strong_circuit_elim hsCd hCy hy_pos_sCd hy_neg_Cy hx₁_cond
        let C₃ := if s = 1 then C₃' else -C₃'
        have hC₃ : M.IsCircuit C₃ := by dsimp [C₃]; split_ifs <;> simp [hC₃']
        have hx₁_3 : x₁ ∈ C₃.support := by dsimp [C₃]; split_ifs <;> simpa using hx₁_3'
        have hC₃_vec := toSignVec_ite_neg s hs_ne C₃'
        have hC₃_sub : C₃.support ⊆ (Cd.support ∪ Cy.support) \ {y} := fun z hz ↦ by
          have hz' : z ∈ C₃'.support := by dsimp [C₃] at hz; split_ifs at hz <;> simpa using hz
          have hz12 := circuit_support_subset_elim hC₃'p hC₃'n hz'
          refine ⟨hz12.1.elim (fun h ↦ Or.inl ?_) Or.inr, hz12.2⟩
          dsimp [sCd] at h; split_ifs at h <;> simpa using h
        have hlt_B : (C₃.support \ B).ncard < n := by
          have hsub : C₃.support \ B ⊆ (Cd.support \ B) \ {y} := fun z ⟨hz3, hzB⟩ ↦ by
            have hz12 := hC₃_sub hz3
            exact ⟨⟨hz12.1.resolve_right fun hzCy ↦
              ((M.anchoredFundCircuit_spec hB_base hy_mem_ground).2.1 hzCy).elim
                hz12.2 hzB, hzB⟩, hz12.2⟩
          exact hnCd ▸ Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
            ⟨hsub.trans Set.sdiff_subset, fun heq ↦ (hsub (heq ▸ ⟨hyC, hyB⟩)).2 rfl⟩)
            ((circuit_support_finite hCd).subset Set.sdiff_subset)
        have hC₃_pos : ∀ z ∈ C₃.support \ H, D z * toSignVec C₃ z = 1 := fun z hz ↦ by
          have hz' : z ∈ C₃'.support := by
            dsimp [C₃] at hz; split_ifs at hz <;> simpa using hz.1
          have hz_sub := hC₃_sub hz.1
          by_cases hzx₀ : z = x₀
          · subst hzx₀
            have hcy : toSignVec Cy z = s := hDy_eq.symm
            have hs_x₀ : toSignVec C₃' z = s := by
              by_contra hne
              have hc_mem : z ∈ sCd.support → toSignVec sCd z = s := fun h1 ↦ by
                have hw : z ∈ Cd.support := by
                  dsimp [sCd] at h1; split_ifs at h1 <;> simpa using h1
                rw [hsCd_vec z, show toSignVec Cd z = 1 from by
                  simpa [hDx₀] using hCd_pos z ⟨hw, hx₀_not⟩, mul_one]
              rcases SignType.trichotomy s with hsn | hz0 | hs1
              · have hp := hz'.resolve_right fun hn ↦ hne (hsn ▸ toSignVec_apply_neg hn)
                refine (hC₃'p hp).1.elim (fun h1 ↦ ?_) fun h2 ↦
                  by rw [toSignVec_apply_pos h2, hsn] at hcy; cases hcy
                have h2 := hc_mem (Or.inl h1)
                rw [toSignVec_apply_pos h1, hsn] at h2; cases h2
              · exact False.elim (hs_ne hz0)
              · have hn := hz'.resolve_left fun hp ↦ hne (hs1 ▸ toSignVec_apply_pos hp)
                refine (hC₃'n hn).1.elim (fun h1 ↦ ?_) fun h2 ↦
                  by rw [toSignVec_apply_neg h2, hs1] at hcy; cases hcy
                have h2 := hc_mem (Or.inr h1)
                rw [toSignVec_apply_neg h1, hs1] at h2; cases h2
            rw [hDx₀, hC₃_vec z, hs_x₀, one_mul, hs_sq]
          · have hz_not_Cy : z ∉ Cy.support := fun hzCy ↦
              ((M.anchoredFundCircuit_spec hB_base hy_mem_ground).2.1 hzCy).elim
                hz_sub.2 fun h ↦ h.elim hzx₀
                  fun hB₁ ↦ hz.2 (M.toMatroid.mem_closure_of_mem' hB₁ (by simp [hME]))
            have hsign_eq : toSignVec C₃' z = toSignVec sCd z := by
              rcases hz' with hzp | hzn
              · exact (toSignVec_apply_pos hzp).trans (toSignVec_apply_pos
                  ((hC₃'p hzp).1.resolve_right fun h ↦ hz_not_Cy (Or.inl h))).symm
              · exact (toSignVec_apply_neg hzn).trans (toSignVec_apply_neg
                  ((hC₃'n hzn).1.resolve_right fun h ↦ hz_not_Cy (Or.inr h))).symm
            rw [hC₃_vec z, hsign_eq, hsCd_vec z, ← mul_assoc s s, hs_sq, one_mul]
            exact hCd_pos z ⟨hz_sub.1.resolve_right hz_not_Cy, hz.2⟩
        have hC₃_not_ortho : ¬ SignedOrthogonal D (toSignVec C₃) := fun hortho ↦ by
          obtain ⟨f, hf⟩ := hortho.mp ⟨x₁, hC₃_pos x₁ ⟨hx₁_3, hx₁_mem.2⟩⟩
          by_cases hfH : f ∈ H
          · rw [hDH f hfH, zero_mul] at hf; cases hf
          · have hfC : f ∈ C₃.support := by_contra fun hf_not ↦
              by rw [toSignVec_apply_notMem hf_not, mul_zero] at hf; cases hf
            rw [hC₃_pos f ⟨hfC, hfH⟩] at hf; cases hf
        exact hC₃_not_ortho (ihn _ hlt_B C₃ hC₃ rfl)
    exact hno _ C₀ hC₀ rfl
  exact ⟨D, hD_ortho, hDx₀, fun e he ↦ hDH e (by
    change e ∈ M.toMatroid.closure B₁; rw [← M.toMatroid.closure_closure B₁]
    exact M.toMatroid.closure_subset_closure hS_sub he)⟩

private lemma signedMatroid_minty_coloring {M : OrientedMatroid.SignedMatroid E}
    [Finite E] (hME : M.E = Set.univ) {ε : E → SignType} (hε : CovectorComplex.IsFullSupport ε)
    {R B W : Set E} (hRB : Disjoint R B) (hRW : Disjoint R W) (hBW : Disjoint B W)
    (hcov : R ∪ B ∪ W = Set.univ) {e₀ : E} (he₀ : e₀ ∈ R) :
    (∃ C : OrientedMatroid.SignedSet E, M.IsCircuit C ∧ C.support ⊆ R ∪ B ∧
        e₀ ∈ C.support ∧ ∀ e ∈ R, ε e * toSignVec C e = 0 ∨ ε e * toSignVec C e = 1) ∨
      (∃ Y ∈ orthogonalCovectors M, Y e₀ = ε e₀ ∧ (∀ e ∈ B, Y e = 0) ∧
        ∀ e ∈ R, ε e * Y e = 0 ∨ ε e * Y e = 1) := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ R' B' W' : Set E, R'.ncard = n → Disjoint R' B' → Disjoint R' W' →
      Disjoint B' W' → R' ∪ B' ∪ W' = Set.univ → e₀ ∈ R' →
      (∃ C : OrientedMatroid.SignedSet E, M.IsCircuit C ∧ C.support ⊆ R' ∪ B' ∧
          e₀ ∈ C.support ∧ ∀ e ∈ R', ε e * toSignVec C e = 0 ∨ ε e * toSignVec C e = 1) ∨
        (∃ Y ∈ orthogonalCovectors M, Y e₀ = ε e₀ ∧ (∀ e ∈ B', Y e = 0) ∧
          ∀ e ∈ R', ε e * Y e = 0 ∨ ε e * Y e = 1) from
    hmain R.ncard R B W rfl hRB hRW hBW hcov he₀
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
    intro R' B' W' hn hR'B' hR'W' hB'W' hcov' he₀'
    by_cases hsing : R' = {e₀}
    · subst hsing
      by_cases hcl : e₀ ∈ M.toMatroid.closure B'
      · obtain ⟨C₀, hC₀sub, hC₀circ, he₀C₀⟩ :=
          (M.toMatroid.mem_closure_iff_exists_isCircuit (Set.disjoint_left.mp hR'B' rfl)).mp hcl
        obtain ⟨C₁, hC₁, hC₁supp⟩ := M.toMatroid_isCircuit_iff.mp hC₀circ
        have he₀C₁ : e₀ ∈ C₁.support := hC₁supp ▸ he₀C₀
        have hsub1 : C₁.support ⊆ {e₀} ∪ B' := fun z hz ↦ by
          have := hC₀sub (hC₁supp ▸ hz); simpa using this
        have hprod_ne : ε e₀ * toSignVec C₁ e₀ ≠ 0 := mul_ne_zero (hε e₀)
          ((CovectorComplex.mem_support _ _).mp ((toSignVec_support C₁).symm ▸ he₀C₁))
        rcases SignType.trichotomy (ε e₀ * toSignVec C₁ e₀) with hneg | h0 | hpos
        · refine Or.inl ⟨-C₁, M.isCircuit_neg hC₁, by simpa using hsub1,
            by simpa using he₀C₁, fun e he ↦ ?_⟩
          rw [Set.mem_singleton_iff.mp he, toSignVec_neg, Pi.neg_apply, mul_neg, hneg]
          right; decide
        · exact False.elim (hprod_ne h0)
        · refine Or.inl ⟨C₁, hC₁, hsub1, he₀C₁, fun e he ↦ ?_⟩
          rw [Set.mem_singleton_iff.mp he, hpos]; exact Or.inr rfl
      · obtain ⟨D, hD_mem, hDe₀, hD_cl⟩ := exists_orthogonalCovector_sep_closure hME hcl
        let Y : E → SignType := fun e ↦ ε e₀ * D e
        have hY_mem : Y ∈ orthogonalCovectors M := fun C hC ↦ by
          rcases SignType.trichotomy (ε e₀) with hneg | h0 | hpos
          · rw [show Y = -D from funext fun e ↦ by simp [Y, hneg], signedOrthogonal_neg_left]
            exact hD_mem C hC
          · exact False.elim (hε e₀ h0)
          · exact (show Y = D from funext fun e ↦ by simp [Y, hpos]) ▸ hD_mem C hC
        refine Or.inr ⟨Y, hY_mem, by simp [Y, hDe₀], fun e heB ↦ by
          simp [Y, hD_cl e (M.toMatroid.subset_closure B' (by simp [hME]) heB)],
          fun e heR ↦ by rw [Set.mem_singleton_iff.mp heR]; simp [Y, hDe₀, hε.mul_self_apply e₀]⟩
    · obtain ⟨x, hxR', hxe₀⟩ : (R' \ {e₀}).Nonempty := by
        by_contra! h_emp
        exact hsing (Set.eq_singleton_iff_unique_mem.mpr ⟨he₀', fun x hx ↦
          by_contra fun hxe ↦ (Set.eq_empty_iff_forall_notMem.mp h_emp x) ⟨hx, hxe⟩⟩)
      have hR''_lt : (R' \ {x}).ncard < n := hn ▸ Set.ncard_lt_ncard
        (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun heq ↦ (heq ▸ hxR').2 rfl⟩)
        (Set.toFinite R')
      have he₀'' : e₀ ∈ R' \ {x} := ⟨he₀', fun h : e₀ = x ↦ hxe₀ h.symm⟩
      have hxB' : x ∉ B' := Set.disjoint_left.mp hR'B' hxR'
      have hxW' : x ∉ W' := Set.disjoint_left.mp hR'W' hxR'
      have hcov_B : (R' \ {x}) ∪ insert x B' ∪ W' = Set.univ := by
        rw [← hcov']; ext z; by_cases hzx : z = x <;> simp [hzx, hxR']
      have hcov_W : (R' \ {x}) ∪ B' ∪ insert x W' = Set.univ := by
        rw [← hcov']; ext z; by_cases hzx : z = x <;> simp [hzx, hxR']
      rcases ih _ hR''_lt (R' \ {x}) (insert x B') W' rfl
          (Set.disjoint_insert_right.mpr ⟨fun h ↦ h.2 rfl, hR'B'.mono_left Set.sdiff_subset⟩)
          (hR'W'.mono_left Set.sdiff_subset) (Set.disjoint_insert_left.mpr ⟨hxW', hB'W'⟩)
          hcov_B he₀'' with
        ⟨CB, hCB, hCBsub, he₀CB, hCBsign⟩ | ⟨YB, hYB, hYBe₀, hYBB, hYBsign⟩
      · have hCBsub' : CB.support ⊆ R' ∪ B' := fun z hz ↦ (hCBsub hz).elim
          (fun h ↦ Or.inl h.1) fun h ↦ h.elim (fun h1 ↦ Or.inl (h1 ▸ hxR')) Or.inr
        by_cases hxCB : ε x * toSignVec CB x = 0 ∨ ε x * toSignVec CB x = 1
        · exact Or.inl ⟨CB, hCB, hCBsub', he₀CB, fun e he ↦
            if hex : e = x then hex ▸ hxCB else hCBsign e ⟨he, hex⟩⟩
        · have hxCB_neg : ε x * toSignVec CB x = -1 := (SignType.trichotomy _).elim id
            fun h ↦ False.elim (h.elim (fun h0 ↦ hxCB (Or.inl h0)) fun h1 ↦ hxCB (Or.inr h1))
          rcases ih _ hR''_lt (R' \ {x}) B' (insert x W') rfl (hR'B'.mono_left Set.sdiff_subset)
              (Set.disjoint_insert_right.mpr ⟨fun h ↦ h.2 rfl, hR'W'.mono_left Set.sdiff_subset⟩)
              (Set.disjoint_insert_right.mpr ⟨hxB', hB'W'⟩) hcov_W he₀'' with
            ⟨CW, hCW, hCWsub, he₀CW, hCWsign⟩ | ⟨YW, hYW, hYWe₀, hYWB, hYWsign⟩
          · refine Or.inl ⟨CW, hCW,
              hCWsub.trans (Set.union_subset_union_left B' Set.sdiff_subset), he₀CW, fun e he ↦ ?_⟩
            by_cases hex : e = x
            · subst hex
              rw [toSignVec_apply_notMem (fun h ↦ (hCWsub h).elim (fun h1 ↦ h1.2 rfl) hxB'),
                mul_zero]
              exact Or.inl rfl
            · exact hCWsign e ⟨he, hex⟩
          · by_cases hxYW : ε x * YW x = 0 ∨ ε x * YW x = 1
            · exact Or.inr ⟨YW, hYW, hYWe₀, hYWB, fun e he ↦
                if hex : e = x then hex ▸ hxYW else hYWsign e ⟨he, hex⟩⟩
            · have hxYW_neg : ε x * YW x = -1 := (SignType.trichotomy _).elim id
                fun h ↦ False.elim (h.elim (fun h0 ↦ hxYW (Or.inl h0)) fun h1 ↦ hxYW (Or.inr h1))
              exfalso
              have he₀_sign : ε e₀ * toSignVec CB e₀ = 1 := (hCBsign e₀ he₀'').resolve_left
                (mul_ne_zero (hε e₀)
                  ((CovectorComplex.mem_support _ _).mp ((toSignVec_support CB).symm ▸ he₀CB)))
              obtain ⟨f, hf⟩ := (hYW CB hCB).mp ⟨e₀, by rw [hYWe₀, he₀_sign]⟩
              have hf_not_B : f ∉ B' := fun hfB ↦ by rw [hYWB f hfB, zero_mul] at hf; cases hf
              have hf_not_W : f ∉ W' := fun hfW ↦ by
                have hfCB : f ∉ CB.support := fun h ↦ (hCBsub' h).elim
                  (fun hR ↦ Set.disjoint_left.mp hR'W' hR hfW)
                  (fun hB ↦ Set.disjoint_left.mp hB'W' hB hfW)
                rw [toSignVec_apply_notMem hfCB, mul_zero] at hf; cases hf
              have hfR : f ∈ R' :=
                ((hcov'.symm ▸ Set.mem_univ f).resolve_right hf_not_W).resolve_right hf_not_B
              have hmul : YW f * toSignVec CB f = (ε f * YW f) * (ε f * toSignVec CB f) := by
                rw [mul_assoc (ε f) (YW f), mul_left_comm (YW f) (ε f),
                  ← mul_assoc (ε f) (ε f), ← mul_assoc, hε.mul_self_apply f, one_mul]
              rw [hmul] at hf
              by_cases hfx : f = x
              · subst hfx; rw [hxYW_neg, hxCB_neg] at hf; cases hf
              · rcases hYWsign f ⟨hfR, hfx⟩ with h1 | h1 <;>
                  rcases hCBsign f ⟨hfR, hfx⟩ with h2 | h2 <;> simp [h1, h2] at hf
      · exact Or.inr ⟨YB, hYB, hYBe₀, fun e heB ↦ hYBB e (Or.inr heB), fun e he ↦
          if hex : e = x then by
            subst hex; rw [hYBB e (Or.inl rfl), mul_zero]; exact Or.inl rfl
          else hYBsign e ⟨he, hex⟩⟩

private lemma eq_of_not_mem_separator {X Y : E → SignType} {g : E}
    (hg : g ∉ CovectorComplex.separator X Y) (hX : X g ≠ 0) (hY : Y g ≠ 0) : Y g = X g := by
  rcases SignType.trichotomy (X g) with hn | hz | hp <;>
    rcases SignType.trichotomy (Y g) with hn' | hz' | hp' <;> first
    | exact hn'.trans hn.symm | exact hp'.trans hp.symm
    | exact False.elim (hX hz) | exact False.elim (hY hz')
    | exact False.elim (hg ⟨by rw [hn, hp'], hX⟩)
    | exact False.elim (hg ⟨by rw [hp, hn']; decide, hX⟩)

/-- **Orthogonal Covector System of a Signed Matroid**: `orthogonalCovectors M` satisfies
`IsOrientedMatroidCovectorSystem` for any finite `M : OrientedMatroid.SignedMatroid E` with
`M.E = Set.univ`. -/
theorem orthogonalCovectors_isOrientedMatroidCovectorSystem
    (M : OrientedMatroid.SignedMatroid E) [Finite E] (hME : M.E = Set.univ) :
    IsOrientedMatroidCovectorSystem (orthogonalCovectors M) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  refine ⟨fun _ _ ↦ signedOrthogonal_zero_left _,
    fun X hX C hC ↦ (signedOrthogonal_neg_left X _).mpr (hX C hC),
    fun X hX Y hY C hC ↦ signedOrthogonal_comp_left (hX C hC) (hY C hC), ?_⟩
  intro X hX Y hY e₀ he₀S
  let S := CovectorComplex.separator X Y; let U := CovectorComplex.comp X Y
  let R : Set E := {g : E | g ∉ S ∧ U g ≠ 0}; let B : Set E := insert e₀ {g : E | g ∉ S ∧ U g = 0}
  let W : Set E := S \ {e₀}
  have hdisjRB : Disjoint R B := Set.disjoint_left.mpr fun _ hgR hgB ↦
    hgB.elim (fun h ↦ hgR.1 (h ▸ he₀S)) fun h ↦ hgR.2 h.2
  have hdisjRW : Disjoint R W := Set.disjoint_left.mpr fun _ hgR hgW ↦ hgR.1 hgW.1
  have hdisjBW : Disjoint B W := Set.disjoint_left.mpr fun _ hgB hgW ↦
    hgB.elim (fun h ↦ hgW.2 h) fun h ↦ h.1 hgW.1
  have hcov : R ∪ B ∪ W = Set.univ := by
    ext g; simp only [Set.mem_union, Set.mem_univ, iff_true, R, B, W, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]; tauto
  let ε : E → SignType := fun g ↦ if U g = -1 then -1 else 1
  have hε : CovectorComplex.IsFullSupport ε := fun g ↦ by dsimp [ε]; split_ifs <;> decide
  have hεU : ∀ g ∈ R, ε g = U g := fun g hgR ↦ by
    rcases SignType.trichotomy (U g) with hn | hz | hp
    · simp [ε, hn]
    · exact False.elim (hgR.2 hz)
    · simp [ε, hp]
  have hZ_for : ∀ f ∈ R, ∃ Z ∈ orthogonalCovectors M,
      Z e₀ = 0 ∧ Z f = U f ∧ ∀ g ∉ S, Z g = 0 ∨ Z g = U g := by
    intro f hfR
    rcases signedMatroid_minty_coloring hME hε hdisjRB hdisjRW hdisjBW hcov hfR with
      ⟨C, hC, hCsub, hfC, hCsign⟩ | ⟨Z, hZmem, hZf, hZB, hZsign⟩
    · exfalso
      have hA_nonneg : ∀ A ∈ ({X, Y} : Set (E → SignType)), ∀ g : E, g ≠ e₀ →
          A g * toSignVec C g = 0 ∨ A g * toSignVec C g = 1 := fun A hA g hge₀ ↦ by
        by_cases hgS : g ∈ S
        · rw [toSignVec_apply_notMem (fun h ↦ (hCsub h).elim (fun hR ↦ hR.1 hgS)
            fun hB ↦ hB.elim hge₀ fun hB' ↦ hB'.1 hgS), mul_zero]; exact Or.inl rfl
        · by_cases hUg : U g = 0
          · have hXg : X g = 0 := by_contra fun hX0 ↦
              hX0 ((CovectorComplex.comp_apply_of_ne_zero Y hX0).symm.trans hUg)
            have hYg : Y g = 0 := (CovectorComplex.comp_apply_of_zero Y hXg).symm.trans hUg
            rcases hA with rfl | rfl <;> simp [hXg, hYg]
          · have hC_pos : U g * toSignVec C g = 0 ∨ U g * toSignVec C g = 1 := by
              simpa [hεU g ⟨hgS, hUg⟩] using hCsign g ⟨hgS, hUg⟩
            have hX_pos : X g * toSignVec C g = 0 ∨ X g * toSignVec C g = 1 :=
              if hXg : X g = 0 then by simp [hXg]
              else (CovectorComplex.comp_apply_of_ne_zero Y hXg).symm ▸ hC_pos
            have hY_pos : Y g * toSignVec C g = 0 ∨ Y g * toSignVec C g = 1 :=
              if hYg : Y g = 0 then by simp [hYg]
              else if hXg : X g = 0 then (CovectorComplex.comp_apply_of_zero Y hXg).symm ▸ hC_pos
              else (eq_of_not_mem_separator hgS hXg hYg) ▸ hX_pos
            rcases hA with rfl | rfl <;> assumption
      have hcontra : ∀ A ∈ orthogonalCovectors M,
          (∀ g : E, A g * toSignVec C g = 0 ∨ A g * toSignVec C g = 1) →
          (∃ e : E, A e * toSignVec C e = 1) → False := fun A hA hpos hex ↦ by
        obtain ⟨q, hq⟩ := (hA C hC).mp hex
        rcases hpos q with hq0 | hq0 <;> rw [hq0] at hq <;> cases hq
      have he₀_sep := (CovectorComplex.mem_separator _ _ _).mp he₀S
      rcases SignType.trichotomy (X e₀ * toSignVec C e₀) with hn | hz | hp
      · have hYe₀ : Y e₀ * toSignVec C e₀ = 1 := by
          rw [(neg_eq_iff_eq_neg.mpr he₀_sep.1).symm, neg_mul, hn]; decide
        exact hcontra Y hY (fun g ↦ if h : g = e₀ then h ▸ Or.inr hYe₀
          else hA_nonneg Y (Or.inr rfl) g h) ⟨e₀, hYe₀⟩
      · have he₀C : e₀ ∉ C.support := fun h ↦ (mul_eq_zero.mp hz).elim he₀_sep.2
          ((CovectorComplex.mem_support _ _).mp ((toSignVec_support C).symm ▸ h))
        have hC_all : ∀ A ∈ ({X, Y} : Set (E → SignType)), ∀ g : E,
            A g * toSignVec C g = 0 ∨ A g * toSignVec C g = 1 := fun A hA g ↦
          if hge₀ : g = e₀ then by
            subst hge₀; rw [toSignVec_apply_notMem he₀C, mul_zero]; exact Or.inl rfl
          else hA_nonneg A hA g hge₀
        have hCf_ne : toSignVec C f ≠ 0 :=
          (CovectorComplex.mem_support _ _).mp ((toSignVec_support C).symm ▸ hfC)
        have hpos_of : ∀ A ∈ ({X, Y} : Set (E → SignType)), A f ≠ 0 → A f * toSignVec C f = 1 :=
          fun A hA hAf ↦ (hC_all A hA f).resolve_left (mul_ne_zero hAf hCf_ne)
        by_cases hXf : X f = 0
        · exact hcontra Y hY (hC_all Y (Or.inr rfl)) ⟨f, hpos_of Y (Or.inr rfl)
            fun h0 ↦ hfR.2 ((CovectorComplex.comp_apply_of_zero Y hXf).trans h0)⟩
        · exact hcontra X hX (hC_all X (Or.inl rfl)) ⟨f, hpos_of X (Or.inl rfl) hXf⟩
      · exact hcontra X hX (fun g ↦ if h : g = e₀ then h ▸ Or.inr hp
          else hA_nonneg X (Or.inl rfl) g h) ⟨e₀, hp⟩
    · refine ⟨Z, hZmem, hZB e₀ (Or.inl rfl), hZf.trans (hεU f hfR), fun g hgS ↦ ?_⟩
      by_cases hUg : U g = 0
      · exact Or.inl (hZB g (Or.inr ⟨hgS, hUg⟩))
      · rcases (by simpa [hεU g ⟨hgS, hUg⟩] using hZsign g ⟨hgS, hUg⟩ :
            U g * Z g = 0 ∨ U g * Z g = 1) with h0 | h1
        · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hUg)
        · right
          have hU2 : U g * U g = 1 := (SignType.trichotomy (U g)).elim (fun h ↦ by rw [h]; rfl)
            (·.elim (fun hz ↦ False.elim (hUg hz)) fun h ↦ by rw [h]; rfl)
          calc Z g = (U g * U g) * Z g := by rw [hU2, one_mul]
            _ = U g * (U g * Z g) := mul_assoc _ _ _
            _ = U g := by rw [h1, mul_one]
  choose Zf hZf_mem hZfe₀ hZff hZf_out using hZ_for
  let Rfin : Finset E := Finset.univ.filter (· ∈ R)
  let Zlist : List (E → SignType) := Rfin.attach.toList.map
    fun p ↦ Zf p.1 (Finset.mem_filter.mp p.2).2
  have hfold_nz : ∀ {g : E}, U g ≠ 0 → ∀ (xs : List (E → SignType)),
      (∀ Z ∈ xs, Z g = 0 ∨ Z g = U g) → (∃ Z ∈ xs, Z g = U g) →
      (xs.foldr CovectorComplex.comp 0) g = U g := by
    intro g hUg xs hxs ⟨W, hW, hWg⟩
    induction xs with
    | nil => simp at hW
    | cons hd tl ih =>
      simp only [List.foldr_cons, CovectorComplex.comp_apply]
      by_cases hhd : hd g = 0
      · simp only [hhd, ne_eq, not_true_eq_false, ↓reduceIte]
        exact (List.mem_cons.mp hW).elim (fun h ↦ False.elim (hUg (hWg.symm.trans (h ▸ hhd))))
          (ih fun Z hZ ↦ hxs Z (by simp [hZ]))
      · simp only [hhd, ne_eq, not_false_eq_true, ↓reduceIte]
        exact (hxs hd (by simp)).resolve_left hhd
  refine ⟨Zlist.foldr CovectorComplex.comp 0,
    foldr_comp_prop (P := (· ∈ orthogonalCovectors M)) (fun _ _ ↦ signedOrthogonal_zero_left _)
      (fun A B hA hB C hC ↦ signedOrthogonal_comp_left (hA C hC) (hB C hC)) Zlist
      (fun Z hZ ↦ by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hZ; exact hZf_mem p.1 _),
    foldr_comp_prop (P := fun Z ↦ Z e₀ = 0) rfl
      (fun A B hA hB ↦ by simp [CovectorComplex.comp_apply, hA, hB]) Zlist
      (fun Z hZ ↦ by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hZ; exact hZfe₀ p.1 _),
    fun g hgS ↦ ?_⟩
  have hZ_out : ∀ Z ∈ Zlist, Z g = 0 ∨ Z g = U g := fun Z hZ ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hZ; exact hZf_out p.1 _ g hgS
  by_cases hUg : U g = 0
  · exact (foldr_comp_prop (P := fun Z ↦ Z g = 0) rfl
      (fun A B hA hB ↦ by simp [CovectorComplex.comp_apply, hA, hB]) Zlist
      (fun Z hZ ↦ (hZ_out Z hZ).elim id fun h ↦ h.trans hUg)).trans hUg.symm
  · have hp : g ∈ Rfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgS, hUg⟩
    exact hfold_nz hUg Zlist hZ_out ⟨Zf g (Finset.mem_filter.mp hp).2,
      List.mem_map.mpr ⟨⟨g, hp⟩, Finset.mem_toList.mpr (Finset.mem_attach Rfin ⟨g, hp⟩), rfl⟩,
      hZff g _⟩

/-- **Minty/Farkas Signed Dichotomy** for any finite signed-circuit oriented matroid `M`. -/
theorem signedMatroid_minty_farkas_dichotomy (M : OrientedMatroid.SignedMatroid E) [Finite E]
    (hME : M.E = Set.univ) (e₀ : E) :
    ((∃ C : OrientedMatroid.SignedSet E, M.IsCircuit C ∧ e₀ ∈ C.pos ∧ C.neg = ∅) ∨
      (∃ D : OrientedMatroid.SignedSet E, IsSignedCocircuit M D ∧ e₀ ∈ D.pos ∧ D.neg = ∅)) ∧
    ¬ ((∃ C : OrientedMatroid.SignedSet E, M.IsCircuit C ∧ e₀ ∈ C.pos ∧ C.neg = ∅) ∧
      (∃ D : OrientedMatroid.SignedSet E, IsSignedCocircuit M D ∧ e₀ ∈ D.pos ∧ D.neg = ∅)) := by
  classical
  have hdisj : ¬ ((∃ C : OrientedMatroid.SignedSet E, M.IsCircuit C ∧ e₀ ∈ C.pos ∧ C.neg = ∅) ∧
      (∃ D : OrientedMatroid.SignedSet E, IsSignedCocircuit M D ∧ e₀ ∈ D.pos ∧ D.neg = ∅)) := by
    rintro ⟨⟨C, hC, heC, hCneg⟩, ⟨D, hD, heD, hDneg⟩⟩
    obtain ⟨f, ⟨_, hfCn⟩ | ⟨hfDn, _⟩⟩ :=
      ((signedSetOrthogonal_iff_signedOrthogonal D C).mpr (hD.1.1 C hC)).mp ⟨e₀, Or.inl ⟨heD, heC⟩⟩
    · rw [hCneg] at hfCn; exact hfCn
    · rw [hDneg] at hfDn; exact hfDn
  refine ⟨?_, hdisj⟩
  rcases signedMatroid_minty_coloring hME (CovectorComplex.isFullSupport_allPos E)
      (R := Set.univ) (B := ∅) (W := ∅) disjoint_bot_right disjoint_bot_right disjoint_bot_right
      (by simp) (Set.mem_univ e₀) with
    ⟨C, hC, -, he₀C, hCsign⟩ | ⟨Y, hYmem, hYe₀, -, hYsign⟩
  · left
    have hCneg : C.neg = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (hCsign x trivial).elim
        (fun h ↦ by
          rw [CovectorComplex.allPos_apply, one_mul, toSignVec_apply_neg hx] at h; cases h)
        fun h ↦ by rw [CovectorComplex.allPos_apply, one_mul, toSignVec_apply_neg hx] at h; cases h
    exact ⟨C, hC, he₀C.resolve_right (fun h ↦ by rw [hCneg] at h; exact h), hCneg⟩
  · right; let _ : Fintype E := Fintype.ofFinite E
    let Sfin : Finset (E → SignType) := Finset.univ.filter
      fun W ↦ W ∈ orthogonalCovectors M ∧ W e₀ = 1 ∧ ∀ e : E, W e = 0 ∨ W e = 1
    obtain ⟨W₀, hW₀_mem, hW₀_min⟩ := Sfin.exists_min_image
      (fun W : E → SignType ↦ (CovectorComplex.support W).ncard)
      ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYmem, by simpa using hYe₀,
        fun e ↦ by simpa using hYsign e trivial⟩⟩
    obtain ⟨hW₀_ortho, hW₀e₀, hW₀nonneg⟩ := (Finset.mem_filter.mp hW₀_mem).2
    have hOM := orthogonalCovectors_isOrientedMatroidCovectorSystem M hME
    have hstep_elim : ∀ {Z : E → SignType} {h : E}, Z ∈ orthogonalCovectors M →
        (Z e₀ = 0 ∨ Z e₀ = 1) → CovectorComplex.support Z ⊆ CovectorComplex.support W₀ →
        Z h = -1 → ∃ U ∈ orthogonalCovectors M, U e₀ = 1 ∧
          CovectorComplex.support U ⊆ CovectorComplex.support W₀ \ {h} ∧
          ({x : E | U x = -1} : Set E) ⊆ {x : E | Z x = -1} \ {h} := by
      intro Z h hZ_ortho hZe₀ hZ_sub hZh
      have hhW : W₀ h = 1 := (hW₀nonneg h).resolve_left fun h0 ↦
        ((CovectorComplex.mem_support _ _).mp (hZ_sub (by change Z h ≠ 0; rw [hZh]; decide))) h0
      obtain ⟨U, hU_ortho, hUh, hU_out⟩ := hOM.strongElimination W₀ hW₀_ortho Z hZ_ortho h
        ⟨by rw [hhW, hZh]; rfl, by rw [hhW]; decide⟩
      have he₀_nsep : e₀ ∉ CovectorComplex.separator W₀ Z := fun hs ↦
        hZe₀.elim (fun h0 ↦ by have h1 := hs.1; rw [hW₀e₀, h0] at h1; cases h1)
          fun h0 ↦ by have h1 := hs.1; rw [hW₀e₀, h0] at h1; cases h1
      have hUe₀ : U e₀ = 1 := by
        rw [hU_out e₀ he₀_nsep, CovectorComplex.comp_apply_of_ne_zero Z (by rw [hW₀e₀]; decide),
          hW₀e₀]
      have hU_sub : CovectorComplex.support U ⊆ CovectorComplex.support W₀ \ {h} := fun x hx ↦
        ⟨if hs : x ∈ CovectorComplex.separator W₀ Z then
            CovectorComplex.separator_subset_support_left W₀ Z hs
          else by
            have hxc : x ∈ CovectorComplex.support (CovectorComplex.comp W₀ Z) := by
              rw [CovectorComplex.mem_support, ← hU_out x hs, ← CovectorComplex.mem_support]
              exact hx
            exact (CovectorComplex.support_comp W₀ Z ▸ hxc).elim id fun hZ ↦ hZ_sub hZ,
         fun hxh ↦ (CovectorComplex.mem_support _ _).mp hx (hxh ▸ hUh)⟩
      have hU_neg : ({x : E | U x = -1} : Set E) ⊆ {x : E | Z x = -1} \ {h} := by
        intro x (hx : U x = -1); refine ⟨?_, fun hxh ↦ by rw [hxh, hUh] at hx; cases hx⟩
        by_cases hx_sep : x ∈ CovectorComplex.separator W₀ Z
        · exact neg_eq_iff_eq_neg.mp (((hW₀nonneg x).resolve_left fun h0 ↦ hx_sep.2 h0) ▸
            hx_sep.1).symm
        · have hxc := hU_out x hx_sep
          rcases hW₀nonneg x with h0 | h1
          · have hxZ0 : Z x = 0 := by_contra fun hZx ↦ (hZ_sub hZx) h0
            rw [CovectorComplex.comp_apply_of_zero Z h0, hxZ0] at hxc; rw [hxc] at hx; cases hx
          · rw [CovectorComplex.comp_apply_of_ne_zero Z (by rw [h1]; decide), h1] at hxc
            rw [hxc] at hx; cases hx
      exact ⟨U, hU_ortho, hUe₀, hU_sub, hU_neg⟩
    have hW₀_min_L : MinimalCovector (orthogonalCovectors M) W₀ := by
      refine ⟨hW₀_ortho, ?_, ?_⟩
      · intro h0; have h := congr_fun h0 e₀; rw [hW₀e₀] at h; cases h
      · intro Z hZ_ortho hZ_ne hZ_sub; by_contra hZ_ssub_ne
        have hZ_ssub : CovectorComplex.support Z ⊂ CovectorComplex.support W₀ :=
          Set.ssubset_iff_subset_ne.mpr ⟨hZ_sub, hZ_ssub_ne⟩
        obtain ⟨U₀, hU₀_ortho, hU₀e₀, hU₀_ssub⟩ : ∃ U₀ ∈ orthogonalCovectors M,
            U₀ e₀ = 1 ∧ CovectorComplex.support U₀ ⊂ CovectorComplex.support W₀ := by
          by_cases hZe₀ : Z e₀ = 0
          · obtain ⟨h, hhZ⟩ : (CovectorComplex.support Z).Nonempty := by
              by_contra! h_emp; exact hZ_ne (funext fun e ↦ by_contra fun hne ↦
                (Set.eq_empty_iff_forall_notMem.mp h_emp e) hne)
            let Z' : E → SignType := if Z h = -1 then Z else -Z
            have hZ'h : Z' h = -1 := by
              dsimp [Z']; split_ifs with h1; · exact h1
              · rcases SignType.trichotomy (Z h) with hn | hz | hp
                · exact False.elim (h1 hn)
                · exact False.elim ((CovectorComplex.mem_support _ _).mp hhZ hz)
                · rw [Pi.neg_apply, hp]
            have hZ'_ortho : Z' ∈ orthogonalCovectors M := by
              dsimp [Z']; split_ifs; exacts [hZ_ortho, hOM.neg_mem hZ_ortho]
            obtain ⟨U₀, hU₀_ortho, hU₀e₀, hU₀_sub, -⟩ := hstep_elim hZ'_ortho
              (Or.inl (by dsimp [Z']; split_ifs <;> simp [hZe₀]))
              (fun x hx ↦ hZ_sub (by dsimp [Z'] at hx; split_ifs at hx <;> simpa using hx)) hZ'h
            exact ⟨U₀, hU₀_ortho, hU₀e₀, hU₀_sub.trans_ssubset (Set.ssubset_iff_subset_ne.mpr
              ⟨Set.sdiff_subset, fun heq ↦ (heq ▸ hZ_sub hhZ).2 rfl⟩)⟩
          · rcases SignType.trichotomy (Z e₀) with hn | hz | hp
            · exact ⟨-Z, hOM.neg_mem hZ_ortho, by simp [hn], by simpa using hZ_ssub⟩
            · exact False.elim (hZe₀ hz)
            · exact ⟨Z, hZ_ortho, hp, hZ_ssub⟩
        let T : Finset (E → SignType) := Finset.univ.filter fun W : E → SignType ↦
          W ∈ orthogonalCovectors M ∧ W e₀ = 1 ∧
            CovectorComplex.support W ⊂ CovectorComplex.support W₀
        obtain ⟨U, hU_mem, hU_min⟩ := T.exists_min_image
          (fun W : E → SignType ↦ ({g : E | W g = -1} : Set E).ncard)
          ⟨U₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU₀_ortho, hU₀e₀, hU₀_ssub⟩⟩
        obtain ⟨hU_ortho, hUe₀, hU_ssub⟩ := (Finset.mem_filter.mp hU_mem).2
        by_cases hneg_empty : ({g : E | U g = -1} : Set E) = ∅
        · have hU_nonneg : ∀ g : E, U g = 0 ∨ U g = 1 := fun g ↦ (SignType.trichotomy (U g)).elim
            (fun hn ↦ False.elim ((Set.eq_empty_iff_forall_notMem.mp hneg_empty g) hn))
            fun h ↦ h.elim Or.inl Or.inr
          have hle := hW₀_min U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_ortho, hUe₀,
            hU_nonneg⟩)
          have hlt := Set.ncard_lt_ncard hU_ssub (Set.toFinite (CovectorComplex.support W₀))
          omega
        · obtain ⟨g, hg_neg⟩ := Set.nonempty_iff_ne_empty.mpr hneg_empty
          obtain ⟨U', hU'_ortho, hU'e₀, hU'_sub, hU'_neg⟩ :=
            hstep_elim hU_ortho (Or.inr hUe₀) hU_ssub.subset hg_neg
          have hU'_ssub : CovectorComplex.support U' ⊂ CovectorComplex.support W₀ :=
            hU'_sub.trans_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun heq ↦ by
              have hgW : g ∈ CovectorComplex.support W₀ :=
                hU_ssub.subset (by change U g ≠ 0; rw [(hg_neg : U g = -1)]; decide)
              exact (heq ▸ hgW).2 rfl⟩)
          have hlt := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
            ⟨hU'_neg.trans Set.sdiff_subset, fun heq ↦ (hU'_neg (heq ▸ hg_neg)).2 rfl⟩)
            (Set.toFinite {x : E | U x = -1})
          have hle := hU_min U' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'_ortho, hU'e₀,
            hU'_ssub⟩)
          omega
    let D : OrientedMatroid.SignedSet E := ⟨{e : E | W₀ e = 1}, ∅, disjoint_bot_right⟩
    have hD_vec : toSignVec D = W₀ := by
      ext e; rcases hW₀nonneg e with h0 | h1
      · rw [toSignVec_apply_notMem (fun h ↦ h.elim (fun hp ↦ by
          change W₀ e = 1 at hp; rw [h0] at hp; cases hp) id), h0]
      · rw [toSignVec_apply_pos (show e ∈ D.pos from h1), h1]
    refine ⟨D, ⟨hD_vec.symm ▸ hW₀_min_L, by simp [hME]⟩, hW₀e₀, rfl⟩

/-! #### Matrix Kernel / Row-Space Orthogonality and Headline Theorem -/

/-- Vectors `c, v : ι → K` with `c ⬝ᵥ v = 0` have signed-orthogonal sign vectors. -/
theorem signedOrthogonal_sign_of_dotProduct_eq_zero {ι K : Type*} [Fintype ι] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {c v : ι → K} (hdot : c ⬝ᵥ v = 0) :
    SignedOrthogonal (fun j ↦ SignType.sign (v j)) (fun j ↦ SignType.sign (c j)) := by
  have hprod : ∀ j : ι, SignType.sign (v j) * SignType.sign (c j) = SignType.sign (v j * c j) :=
    fun j ↦ (sign_mul (v j) (c j)).symm
  have hsum : ∑ j : ι, v j * c j = 0 := by simpa [dotProduct, mul_comm] using hdot
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · rw [hprod e, sign_eq_one_iff] at he; by_contra! hno
    linarith [Finset.sum_pos' (fun j _ ↦ by_contra fun hlt ↦
      hno j (by rw [hprod j, sign_neg (lt_of_not_ge hlt)])) ⟨e, Finset.mem_univ e, he⟩]
  · rw [hprod f, sign_eq_neg_one_iff] at hf; by_contra! hno
    linarith [Finset.sum_neg' (fun j _ ↦ by_contra fun hgt ↦
      hno j (by rw [hprod j, sign_pos (lt_of_not_ge hgt)])) ⟨f, Finset.mem_univ f, hf⟩]

/-- For `A : Matrix (Fin r) (Fin m) K`, `c ∈ ker A.mulVecLin` and `v ∈ span(A.row)` satisfy
`c ⬝ᵥ v = 0` and are signed orthogonal. -/
theorem matrix_ker_rowSpan_orthogonal {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r m : ℕ} (A : Matrix (Fin r) (Fin m) K)
    {c v : Fin m → K} (hc : c ∈ LinearMap.ker A.mulVecLin)
    (hv : v ∈ Submodule.span K (Set.range A.row)) :
    c ⬝ᵥ v = 0 ∧
      SignedOrthogonal (fun j ↦ SignType.sign (v j)) (fun j ↦ SignType.sign (c j)) := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv; obtain ⟨y, hy⟩ := hv
  rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul K (A.row i))] at hy
  have hv_eq : v = Aᵀ *ᵥ (y : Fin r → K) := by
    ext j; have hj := congr_fun hy j
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul] at hj
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj.symm
  have hAc : A *ᵥ c = 0 := hc
  have hdot : c ⬝ᵥ v = 0 := by
    rw [hv_eq, Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, hAc,
      dotProduct_zero]
  exact ⟨hdot, signedOrthogonal_sign_of_dotProduct_eq_zero hdot⟩

/-- **Circuit–Covector Orthogonality Theorem**: for any finite `M : OrientedMatroid.SignedMatroid E`
(`hME : M.E = Set.univ`), `orthogonalCovectors M` is an `IsOrientedMatroidCovectorSystem`, every
signed circuit of `M` is signed orthogonal to every covector in `orthogonalCovectors M`, and
Minty/Farkas signed dichotomy holds. -/
theorem orientedMatroid_circuitCovector_orthogonality (M : OrientedMatroid.SignedMatroid E)
    [Finite E] (hME : M.E = Set.univ) :
    IsOrientedMatroidCovectorSystem (orthogonalCovectors M) ∧
      (∀ C : OrientedMatroid.SignedSet E, M.IsCircuit C →
        ∀ X ∈ orthogonalCovectors M, SignedOrthogonal X (toSignVec C)) ∧
      (∀ e : E,
        ((∃ C : OrientedMatroid.SignedSet E, M.IsCircuit C ∧ e ∈ C.pos ∧ C.neg = ∅) ∨
          (∃ D : OrientedMatroid.SignedSet E,
            IsSignedCocircuit M D ∧ e ∈ D.pos ∧ D.neg = ∅)) ∧
        ¬ ((∃ C : OrientedMatroid.SignedSet E, M.IsCircuit C ∧ e ∈ C.pos ∧ C.neg = ∅) ∧
          (∃ D : OrientedMatroid.SignedSet E,
            IsSignedCocircuit M D ∧ e ∈ D.pos ∧ D.neg = ∅))) :=
  ⟨orthogonalCovectors_isOrientedMatroidCovectorSystem M hME,
    fun C hC _ hX ↦ hX C hC, fun e ↦ signedMatroid_minty_farkas_dichotomy M hME e⟩

end Orthogonality

/-! ### 3. Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 3`: the realizable covector system of the
1-dimensional rational subspace spanned by `![(1 : ℚ), 1, -1]` satisfies
`IsOrientedMatroidCovectorSystem` and contains distinct nonzero covectors. -/
theorem exists_isOrientedMatroidCovectorSystem_finThree :
    ∃ W : Submodule ℚ (Fin 3 → ℚ),
      IsOrientedMatroidCovectorSystem (subspaceCovectors W) ∧
      (![(1 : SignType), 1, -1] ∈ subspaceCovectors W) ∧
      (![(-1 : SignType), -1, 1] ∈ subspaceCovectors W) ∧
      (![(1 : SignType), 1, -1] ≠ 0) ∧
      (![(1 : SignType), 1, -1] ≠ ![(-1 : SignType), -1, 1]) := by
  let v : Fin 3 → ℚ := ![(1 : ℚ), 1, -1]
  let W : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {v}
  have hv : v ∈ W := Submodule.subset_span (Set.mem_singleton v)
  refine ⟨W, subspaceCovectors_isOrientedMatroidCovectorSystem W,
    ⟨v, hv, ?_⟩, ⟨-v, W.neg_mem hv, ?_⟩, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [v]
  · ext i; fin_cases i <;> simp [v]
  · intro h0; cases congr_fun h0 0
  · intro heq; cases congr_fun heq 0

/-- Negative sharpness witness on `Fin 2`: `{X : Fin 2 → SignType | X = 0 ∨ IsFullSupport X}`
(consisting of `0` and the four full-support sign vectors) contains `0`, is closed under
negation and composition, yet fails `IsOrientedMatroidCovectorSystem` (strong elimination)
at `e = 0`. -/
theorem not_isOrientedMatroidCovectorSystem_finTwo :
    (0 : Fin 2 → SignType) ∈
        ({X : Fin 2 → SignType | X = 0 ∨ CovectorComplex.IsFullSupport X}) ∧
      (∀ X ∈ ({X : Fin 2 → SignType | X = 0 ∨ CovectorComplex.IsFullSupport X}), -X ∈
        ({X : Fin 2 → SignType | X = 0 ∨ CovectorComplex.IsFullSupport X})) ∧
      (∀ X ∈ ({X : Fin 2 → SignType | X = 0 ∨ CovectorComplex.IsFullSupport X}),
        ∀ Y ∈ ({X : Fin 2 → SignType | X = 0 ∨ CovectorComplex.IsFullSupport X}),
          CovectorComplex.comp X Y ∈
            ({X : Fin 2 → SignType | X = 0 ∨ CovectorComplex.IsFullSupport X})) ∧
      ¬ IsOrientedMatroidCovectorSystem
        ({X : Fin 2 → SignType | X = 0 ∨ CovectorComplex.IsFullSupport X}) := by
  refine ⟨Or.inl rfl, fun X hX ↦ hX.elim (fun h ↦ Or.inl (by simp [h]))
    (fun h ↦ Or.inr ((CovectorComplex.isFullSupport_neg X).mpr h)),
    fun X hX Y hY ↦ hX.elim (fun h ↦ by simpa [h, CovectorComplex.zero_comp] using hY)
      (fun h ↦ by simpa [CovectorComplex.comp_eq_left_of_isFullSupport h Y] using Or.inr h), ?_⟩
  intro hOM
  obtain ⟨Z, hZ, hZ0, hZ1⟩ := hOM.strongElimination _
    (Or.inr (CovectorComplex.isFullSupport_allPos (Fin 2))) _
    (Or.inr (CovectorComplex.isFullSupport_singleNeg (0 : Fin 2))) (0 : Fin 2)
    (by simp [CovectorComplex.mem_separator])
  have hZ1_val : Z 1 = 1 := by
    rw [hZ1 1 (by simp [CovectorComplex.mem_separator])]; simp [CovectorComplex.comp_apply]
  exact hZ.elim (fun h ↦ by simp [h] at hZ1_val) (fun h ↦ h 0 hZ0)

/-- Concrete witness instantiating `orientedMatroid_circuitCovector_orthogonality` on
`OrientedMatroid.uniformTwoThreeSignedMatroid`: exhibits the covector system property, signed
orthogonality of `toSignVec uniformTwoThreeCircuit` to `D := ({0, 2}, ∅)`, and the Minty/Farkas
cocircuit outcome at `0`. -/
theorem orientedMatroid_circuitCovector_orthogonality_uniformTwoThree :
    let M := OrientedMatroid.uniformTwoThreeSignedMatroid
    let D : OrientedMatroid.SignedSet (Fin 3) := ⟨{0, 2}, ∅, disjoint_bot_right⟩
    IsOrientedMatroidCovectorSystem (orthogonalCovectors M) ∧ IsSignedCocircuit M D ∧
      SignedOrthogonal (toSignVec D) (toSignVec OrientedMatroid.uniformTwoThreeCircuit) ∧
      (0 : Fin 3) ∈ D.pos ∧ D.neg = ∅ ∧
      ¬ ∃ C, M.IsCircuit C ∧ (0 : Fin 3) ∈ C.pos ∧ C.neg = ∅ := by
  let M := OrientedMatroid.uniformTwoThreeSignedMatroid
  let D : OrientedMatroid.SignedSet (Fin 3) := ⟨{0, 2}, ∅, disjoint_bot_right⟩
  have hMain := orientedMatroid_circuitCovector_orthogonality M rfl
  have hDC : SignedOrthogonal (toSignVec D) (toSignVec OrientedMatroid.uniformTwoThreeCircuit) :=
    ⟨fun _ ↦ ⟨2, by rw [toSignVec_apply_pos (Or.inr rfl), toSignVec_apply_neg rfl]; rfl⟩,
     fun _ ↦ ⟨0, by rw [toSignVec_apply_pos (Or.inl rfl), toSignVec_apply_pos (Or.inl rfl)]; rfl⟩⟩
  have hD_ortho : toSignVec D ∈ orthogonalCovectors M := by
    rintro C (rfl | rfl); · exact hDC
    · rw [toSignVec_neg]; exact (signedOrthogonal_neg_right _ _).mpr hDC
  have hD_coc : IsSignedCocircuit M D := by
    refine ⟨⟨hD_ortho, fun h0 ↦ by simpa [D, toSignVec_apply_pos] using congr_fun h0 0,
      fun X hX hX0 hsub ↦ Set.Subset.antisymm hsub fun e he ↦ ?_⟩, Set.subset_univ _⟩
    have hX1 : X 1 = 0 := by_contra fun h1 ↦
      (toSignVec_support D ▸ hsub h1).elim (by simp [D]) id
    have hXO := hX OrientedMatroid.uniformTwoThreeCircuit (Or.inl rfl)
    have hCi : ∀ i : Fin 3, toSignVec OrientedMatroid.uniformTwoThreeCircuit i ≠ 0 := fun i ↦
      (CovectorComplex.mem_support _ _).mp
        (by simp [OrientedMatroid.uniformTwoThreeCircuit_support])
    have hsupp2 : ∀ i : Fin 3, X i ≠ 0 → ∃ j : Fin 3, j ≠ i ∧ X j ≠ 0 := fun i hi ↦ by
      rcases SignType.trichotomy (X i * toSignVec OrientedMatroid.uniformTwoThreeCircuit i) with
        hn | hz | hp
      · obtain ⟨j, hj⟩ := hXO.mpr ⟨i, hn⟩
        exact ⟨j, (fun hji ↦ by subst hji; rw [hn] at hj; cases hj), fun h0 ↦ by simp [h0] at hj⟩
      · exact False.elim ((mul_eq_zero.mp hz).elim hi (hCi i))
      · obtain ⟨j, hj⟩ := hXO.mp ⟨i, hp⟩
        exact ⟨j, (fun hji ↦ by subst hji; rw [hp] at hj; cases hj), fun h0 ↦ by simp [h0] at hj⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hX0; obtain ⟨j, hjk, hj⟩ := hsupp2 k hk
    rw [CovectorComplex.mem_support]
    rcases (toSignVec_support D ▸ he) with (rfl | rfl) | hno
    · by_contra h0; fin_cases k <;> fin_cases j <;> simp_all
    · by_contra h2; fin_cases k <;> fin_cases j <;> simp_all
    · exact False.elim hno
  exact ⟨hMain.1, hD_coc, hMain.2.1 _ (Or.inl rfl) _ hD_ortho, Or.inl rfl, rfl,
    fun hC ↦ (hMain.2.2 0).2 ⟨hC, ⟨D, hD_coc, Or.inl rfl, rfl⟩⟩⟩

end Witnesses

end Combinatorics.ZaslavskyWhitneyEdmonds
