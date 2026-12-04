module

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Irreducible Metzler Matrices, Spectral Abscissa, and Continuous-Time Identifiability

Perron–Frobenius theory for irreducible Metzler matrices (`PaperLib.Matrix.IsMetzlerIrreducible`),
positive-diagonal primitivity shifts, 2 × 2 block-triangular reduction, spectral abscissa
(`PaperLib.Matrix.spectralAbscissa`), Perron projection
(`PaperLib.Matrix.IsMetzlerIrreducible.perronProjection`), continuous-time exponential
identifiability, and `Fin 2` witnesses.

## Main declarations

`PaperLib.Matrix.IsMetzlerIrreducible`, `PaperLib.Matrix.isMetzlerIrreducible_def`,
`PaperLib.Matrix.isMetzlerIrreducible_iff`, `PaperLib.Matrix.IsMetzlerIrreducible.isMetzler`,
`PaperLib.Matrix.IsMetzlerIrreducible.nonempty`, `PaperLib.Matrix.IsMetzlerIrreducible.transpose`,
`PaperLib.Matrix.isMetzlerIrreducible_transpose_iff`,
`PaperLib.Matrix.isMetzlerIrreducible_add_diagonal_iff`,
`PaperLib.Matrix.isMetzlerIrreducible_add_smul_one_iff`,
`PaperLib.Matrix.isMetzlerIrreducible_submatrix_equiv_iff`,
`PaperLib.Matrix.IsEntrywiseNonneg.isPrimitive_of_isIrreducible_of_diag_pos`,
`PaperLib.Matrix.IsMetzlerIrreducible.isIrreducible_add_smul_one`,
`PaperLib.Matrix.IsMetzlerIrreducible.isPrimitive_add_smul_one`,
`PaperLib.Matrix.isMetzlerIrreducible_iff_exists_forall_ge_isIrreducible`,
`PaperLib.Matrix.exists_equiv_fromBlocks_of_isMetzler_not_isMetzlerIrreducible`,
`PaperLib.Matrix.spectralAbscissa`, `PaperLib.Matrix.spectralAbscissa_def`,
`PaperLib.Matrix.finite_spectrum_map_ofReal`, `PaperLib.Matrix.nonempty_spectrum_map_ofReal`,
`PaperLib.Matrix.spectralAbscissa_transpose`, `PaperLib.Matrix.spectralAbscissa_add_smul_one`,
`PaperLib.Matrix.metzlerShiftBound`, `PaperLib.Matrix.metzlerShiftBound_def`,
`PaperLib.Matrix.lt_add_metzlerShiftBound`,
`PaperLib.Matrix.IsMetzlerIrreducible.perronProjection`,
`PaperLib.Matrix.IsMetzlerIrreducible.perronProjection_def`,
`PaperLib.Matrix.IsMetzlerIrreducible.spectralAbscissa_eq_perronRoot_sub`,
`PaperLib.Matrix.IsMetzlerIrreducible.spectralAbscissa_mem_spectrum`,
`PaperLib.Matrix.IsMetzlerIrreducible.re_lt_spectralAbscissa_of_mem_spectrum`,
`PaperLib.Matrix.IsMetzlerIrreducible.exists_normalized_eigenvectors`,
`PaperLib.Matrix.IsMetzlerIrreducible.vecMulVec_eq_perronProjection`,
`PaperLib.Matrix.IsMetzlerIrreducible.perronProjection_pos`,
`PaperLib.Matrix.IsMetzlerIrreducible.perronProjection_mul_self`,
`PaperLib.Matrix.IsMetzlerIrreducible.mul_perronProjection`,
`PaperLib.Matrix.IsMetzlerIrreducible.perronProjection_mul`,
`PaperLib.Matrix.IsMetzlerIrreducible.transpose_perronProjection`,
`PaperLib.Matrix.IsMetzlerIrreducible.perronProjection_mulVec_pos`,
`PaperLib.Matrix.exp_smul_add_smul_one`,
`PaperLib.Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt`,
`PaperLib.Matrix.exp_smul_mulVec_of_mulVec_eq_smul`,
`PaperLib.Matrix.IsMetzlerIrreducible.eq_spectralAbscissa_of_hasDerivWithinAt_eq`,
`PaperLib.Matrix.exists_hasDerivWithinAt_eq_spectralAbscissa_fin_two`,
`PaperLib.Matrix.exists_hasDerivWithinAt_ne_spectralAbscissa_fin_two_diag`.

## References

* L. Farina and S. Rinaldi, *Positive Linear Systems: Theory and Applications*,
  John Wiley & Sons, 2000, doi:10.1002/9781118033029.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  SIAM, 1994, doi:10.1137/1.9781611971262.
* R. S. Varga, *Matrix Iterative Analysis*, Springer-Verlag Berlin Heidelberg, 2000,
  doi:10.1007/978-3-642-05156-2.
* J. V. Burke and M. L. Overton, *Differential properties of the spectral abscissa and the
  spectral radius for analytic matrix-valued mappings*, Nonlinear Analysis (1994),
  doi:10.1016/0362-546x(94)90090-6.
-/

public section

open Filter
open scoped Matrix Topology

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Metzler irreducibility, primitivity shifts, and block-triangular reducibility -/

section Irreducibility

private lemma compl_nonempty_of_ne_univ {n : Type*} [Fintype n] [DecidableEq n] {s : Finset n}
    (hsu : s ≠ Finset.univ) : sᶜ.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro h; apply hsu; ext x
  simpa using (h ▸ Finset.notMem_empty x : x ∉ sᶜ)

private lemma compl_ne_univ_of_nonempty {n : Type*} [Fintype n] [DecidableEq n] {s : Finset n}
    (hs : s.Nonempty) : sᶜ ≠ Finset.univ := fun h ↦
  let ⟨x, hx⟩ := hs; (Finset.mem_compl.mp (h ▸ Finset.mem_univ x)) hx

private lemma image_equiv_ne_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α ≃ β) {s : Finset α} (hs : s ≠ Finset.univ) : s.image f ≠ Finset.univ := by
  intro hu; apply hs; ext x
  rcases Finset.mem_image.mp (hu ▸ Finset.mem_univ (f x)) with ⟨a, ha, hae⟩
  simpa [f.injective hae] using ha

section Basic
variable {n R : Type*} [Fintype n] [Zero R] [LE R]

/-- A matrix `A : Matrix n n R` is **Metzler-irreducible** if it is Metzler, `n` is nonempty, and
every proper nonempty `s ⊂ Finset.univ` receives some `A i j ≠ 0` with `i ∉ s` and `j ∈ s`. -/
@[expose]
def IsMetzlerIrreducible (A : Matrix n n R) : Prop :=
  A.IsMetzler ∧ Nonempty n ∧
    ∀ s : Finset n, s.Nonempty → s ≠ Finset.univ → ∃ i ∉ s, ∃ j ∈ s, A i j ≠ 0

/-- Definitional expansion of `PaperLib.Matrix.IsMetzlerIrreducible`. -/
theorem isMetzlerIrreducible_def (A : Matrix n n R) :
    IsMetzlerIrreducible A ↔ A.IsMetzler ∧ Nonempty n ∧
      ∀ s : Finset n, s.Nonempty → s ≠ Finset.univ → ∃ i ∉ s, ∃ j ∈ s, A i j ≠ 0 := Iff.rfl

/-- `IsMetzlerIrreducible A` holds iff `A` is Metzler, `n` is nonempty, and no proper nonempty
coordinate subset is isolated from incoming nonzero entries. -/
@[grind =]
theorem isMetzlerIrreducible_iff {A : Matrix n n R} :
    IsMetzlerIrreducible A ↔ A.IsMetzler ∧ Nonempty n ∧
      ∀ s : Finset n, s.Nonempty → s ≠ Finset.univ → ∃ i ∉ s, ∃ j ∈ s, A i j ≠ 0 := Iff.rfl

/-- Extract `A.IsMetzler` from `IsMetzlerIrreducible A`. -/
theorem IsMetzlerIrreducible.isMetzler {A : Matrix n n R} (hA : IsMetzlerIrreducible A) :
    A.IsMetzler := hA.1

/-- Extract `Nonempty n` from `IsMetzlerIrreducible A`. -/
theorem IsMetzlerIrreducible.nonempty {A : Matrix n n R} (hA : IsMetzlerIrreducible A) :
    Nonempty n := hA.2.1

/-- Transposition preserves Metzler irreducibility. -/
theorem IsMetzlerIrreducible.transpose {A : Matrix n n R} (hA : IsMetzlerIrreducible A) :
    IsMetzlerIrreducible Aᵀ := by
  classical
  refine ⟨hA.isMetzler.transpose, hA.nonempty, fun s hs hsu ↦ ?_⟩
  obtain ⟨j, hj, i, hi, hji⟩ :=
    hA.2.2 sᶜ (compl_nonempty_of_ne_univ hsu) (compl_ne_univ_of_nonempty hs)
  exact ⟨i, Finset.mem_compl.mp hi, j, by simpa using hj, by simpa using hji⟩

/-- Metzler irreducibility is invariant under transposition. -/
theorem isMetzlerIrreducible_transpose_iff {A : Matrix n n R} :
    IsMetzlerIrreducible Aᵀ ↔ IsMetzlerIrreducible A :=
  ⟨fun h ↦ by simpa using h.transpose, IsMetzlerIrreducible.transpose⟩

end Basic

section Invariance
variable {n : Type*} [Fintype n]

private lemma isMetzlerIrreducible_congr_offDiag {R : Type*} [Zero R] [LE R]
    {A B : Matrix n n R} (hM : B.IsMetzler ↔ A.IsMetzler) (hoff : ∀ i j, i ≠ j → B i j = A i j) :
    IsMetzlerIrreducible B ↔ IsMetzlerIrreducible A := by
  simp only [isMetzlerIrreducible_iff, hM]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h s hs hsu <;> obtain ⟨i, hi, j, hj, hij⟩ := h s hs hsu
  · exact ⟨i, hi, j, hj, by rwa [← hoff i j (fun heq ↦ hi (heq ▸ hj))]⟩
  · exact ⟨i, hi, j, hj, by rwa [hoff i j (fun heq ↦ hi (heq ▸ hj))]⟩

/-- Adding an arbitrary diagonal matrix leaves Metzler irreducibility unchanged. -/
theorem isMetzlerIrreducible_add_diagonal_iff [DecidableEq n] {R : Type*} [AddZeroClass R] [LE R]
    (A : Matrix n n R) (d : n → R) :
    IsMetzlerIrreducible (A + Matrix.diagonal d) ↔ IsMetzlerIrreducible A :=
  isMetzlerIrreducible_congr_offDiag (isMetzler_add_diagonal_iff A d) fun i j hij ↦ by simp [hij]

/-- Adding an arbitrary scalar multiple of the identity leaves Metzler irreducibility unchanged. -/
theorem isMetzlerIrreducible_add_smul_one_iff [DecidableEq n] {R : Type*} [Semiring R] [LE R]
    (A : Matrix n n R) (c : R) :
    IsMetzlerIrreducible (A + c • (1 : Matrix n n R)) ↔ IsMetzlerIrreducible A :=
  isMetzlerIrreducible_congr_offDiag (isMetzler_add_smul_one_iff A c) fun i j hij ↦ by simp [hij]

/-- Reindexing rows and columns by an equivalence preserves Metzler irreducibility. -/
theorem isMetzlerIrreducible_submatrix_equiv_iff {m R : Type*} [Fintype m] [Zero R] [LE R]
    (A : Matrix n n R) (e : m ≃ n) :
    IsMetzlerIrreducible (A.submatrix e e) ↔ IsMetzlerIrreducible A := by
  classical
  have hM : (A.submatrix e e).IsMetzler ↔ A.IsMetzler := by
    rw [isMetzler_iff, isMetzler_iff]
    exact ⟨fun h i j hij ↦ by simpa using h (e.symm i) (e.symm j) (e.symm.injective.ne hij),
      fun h i j hij ↦ h (e i) (e j) (e.injective.ne hij)⟩
  simp only [isMetzlerIrreducible_iff, hM, e.nonempty_congr]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h s hs hsu ↦ ?_, fun h s hs hsu ↦ ?_⟩
  · obtain ⟨i, hi, j, hj, hij⟩ :=
      h (s.image e.symm) (hs.image e.symm) (image_equiv_ne_univ e.symm hsu)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨e i, fun hm ↦ hi (Finset.mem_image.mpr ⟨e i, hm, e.symm_apply_apply i⟩),
      e (e.symm a), by simpa using ha, hij⟩
  · obtain ⟨i, hi, j, hj, hij⟩ := h (s.image e) (hs.image e) (image_equiv_ne_univ e hsu)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨e.symm i, fun hm ↦ hi (Finset.mem_image.mpr ⟨e.symm i, hm, e.apply_symm_apply i⟩),
      a, ha, by simpa using hij⟩

end Invariance

section PrimitivityAndReducibility

/-- An entrywise nonnegative irreducible matrix with strictly positive diagonal entries is
primitive. -/
theorem IsEntrywiseNonneg.isPrimitive_of_isIrreducible_of_diag_pos {n R : Type*}
    [Fintype n] [DecidableEq n] [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {B : Matrix n n R} (hB : B.IsEntrywiseNonneg) (hBirr : B.IsIrreducible)
    (hdiag : ∀ i, 0 < B i i) : B.IsPrimitive := by
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ hB i j
  choose k _ hk using (isIrreducible_iff_exists_pow_pos hBnn).mp hBirr
  let N : ℕ := (Finset.univ.sup fun p : n × n ↦ k p.1 p.2) + 1
  have hdiag_pow (d : ℕ) (i : n) : 0 < (B ^ d) i i := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (pow_apply_nonneg hBnn d i l) (hBnn l i))
        ⟨i, Finset.mem_univ i, mul_pos ih (hdiag i)⟩
  refine ⟨hBnn, N, Nat.succ_pos _, fun i j ↦ ?_⟩
  have hle : k i j ≤ N :=
    (Finset.le_sup (f := fun p : n × n ↦ k p.1 p.2) (Finset.mem_univ (i, j))).trans (Nat.le_succ _)
  rw [(Nat.sub_add_cancel hle).symm, pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun l _ ↦ mul_nonneg (pow_apply_nonneg hBnn _ i l) (pow_apply_nonneg hBnn _ l j))
    ⟨i, Finset.mem_univ i, mul_pos (hdiag_pow (N - k i j) i) (hk i j)⟩

/-- Shifting the diagonal of a Metzler-irreducible matrix so that every diagonal entry becomes
strictly positive produces an entrywise nonnegative irreducible matrix (including `n = 1`). -/
theorem IsMetzlerIrreducible.isIrreducible_add_smul_one {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [LinearOrder R]
    {A : Matrix n n R} (hA : IsMetzlerIrreducible A) {δ : R} (hδ : ∀ i, 0 < A i i + δ) :
    (A + δ • (1 : Matrix n n R)).IsIrreducible := by
  classical
  let B : Matrix n n R := A + δ • (1 : Matrix n n R)
  refine ⟨fun i j ↦ by
      by_cases hij : i = j; · subst hij; simpa [B] using (hδ i).le
      · simpa [B, hij] using hA.isMetzler.offDiag hij, fun i j ↦ ?_⟩
  let _ : Quiver n := toQuiver B
  let reach : Finset n := Finset.univ.filter fun k ↦ Nonempty (Quiver.Path i k)
  have hreach_univ : reach = Finset.univ := by
    by_contra hne
    obtain ⟨u, hu_not, v, hv_in, huv⟩ := hA.2.2 reachᶜ (compl_nonempty_of_ne_univ hne)
      (compl_ne_univ_of_nonempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨Quiver.Path.nil⟩⟩⟩)
    have hv : v ∉ reach := Finset.mem_compl.mp hv_in
    have huv_ne : u ≠ v := fun heq ↦ hv (heq ▸ by simpa using hu_not)
    obtain ⟨p⟩ := (Finset.mem_filter.mp (by simpa using hu_not : u ∈ reach)).2
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨p.cons (PLift.up
      (by simpa [B, huv_ne] using lt_of_le_of_ne (hA.isMetzler.offDiag huv_ne) huv.symm))⟩⟩)
  obtain ⟨p⟩ := (Finset.mem_filter.mp (hreach_univ ▸ Finset.mem_univ j)).2
  exact ⟨(Quiver.Hom.toPath (PLift.up (by simpa [B] using hδ i : 0 < B i i))).comp p,
    by simp [Quiver.Path.length_comp, Quiver.Path.length_toPath]⟩

/-- Shifting the diagonal of a Metzler-irreducible matrix so that every diagonal entry becomes
strictly positive produces a primitive matrix. -/
theorem IsMetzlerIrreducible.isPrimitive_add_smul_one {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix n n R} (hA : IsMetzlerIrreducible A) {δ : R} (hδ : ∀ i, 0 < A i i + δ) :
    (A + δ • (1 : Matrix n n R)).IsPrimitive :=
  let hB := hA.isIrreducible_add_smul_one hδ
  IsEntrywiseNonneg.isPrimitive_of_isIrreducible_of_diag_pos (fun i j ↦ hB.nonneg i j) hB
    fun i ↦ by simpa using hδ i

/-- Characterization of Metzler irreducibility via large diagonal shifts on a nonempty finite
index type: `A` is Metzler-irreducible iff `A` is Metzler and `A + δ • 1` is irreducible for all
sufficiently large `δ : ℝ`. -/
theorem isMetzlerIrreducible_iff_exists_forall_ge_isIrreducible {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix n n ℝ) :
    IsMetzlerIrreducible A ↔
      A.IsMetzler ∧ ∃ δ₀ : ℝ, ∀ δ ≥ δ₀, (A + δ • (1 : Matrix n n ℝ)).IsIrreducible := by
  refine ⟨fun hA ↦ ⟨hA.isMetzler, 1 + ∑ i : n, max (-A i i) 0, fun δ hδ ↦
      hA.isIrreducible_add_smul_one fun i ↦ ?_⟩, fun ⟨hM, δ₀, hδ₀⟩ ↦ ?_⟩
  · linarith [(le_max_left (-A i i) 0).trans <|
      Finset.single_le_sum (fun j _ ↦ le_max_right (-A j j) 0) (Finset.mem_univ i)]
  · refine ⟨hM, ‹Nonempty n›, fun s ⟨j, hj⟩ hsu ↦ ?_⟩
    obtain ⟨i, hi_c⟩ := compl_nonempty_of_ne_univ hsu
    let _ : Quiver n := toQuiver (A + δ₀ • (1 : Matrix n n ℝ))
    obtain ⟨p, _⟩ := (hδ₀ δ₀ le_rfl).connected i j
    have hcross : ∀ {a b : n} (q : Quiver.Path a b), a ∉ s → b ∈ s →
        ∃ u ∉ s, ∃ v ∈ s, 0 < (A + δ₀ • (1 : Matrix n n ℝ)) u v := fun q ha hb ↦ by
      induction q with
      | nil => exact False.elim (ha hb)
      | @cons c d q' e ih => exact if hc : c ∈ s then ih hc else ⟨c, hc, d, hb, e.down⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hcross p (Finset.mem_compl.mp hi_c) hj
    exact ⟨u, hu, v, hv, by simpa [show u ≠ v from fun heq ↦ hu (heq ▸ hv)] using huv.ne'⟩

universe u

/-- Any reducible Metzler matrix on a nonempty finite index type admits an index permutation
bringing it into 2 × 2 lower-block-triangular form with nonempty diagonal blocks and zero
upper-right block. -/
theorem exists_equiv_fromBlocks_of_isMetzler_not_isMetzlerIrreducible {n : Type u} {R : Type*}
    [Fintype n] [Zero R] [LE R] [Nonempty n] {A : Matrix n n R} (hM : A.IsMetzler)
    (hnot : ¬ IsMetzlerIrreducible A) :
    ∃ (κ₁ κ₂ : Type u) (_ : Nonempty κ₁) (_ : Nonempty κ₂) (e : κ₁ ⊕ κ₂ ≃ n)
      (A₁₁ : Matrix κ₁ κ₁ R) (A₂₁ : Matrix κ₂ κ₁ R) (A₂₂ : Matrix κ₂ κ₂ R),
      A.submatrix e e = Matrix.fromBlocks A₁₁ 0 A₂₁ A₂₂ := by
  classical
  have hcut : ∃ s : Finset n, s.Nonempty ∧ s ≠ Finset.univ ∧ ∀ i ∉ s, ∀ j ∈ s, A i j = 0 := by
    by_contra h; push Not at h; exact hnot ⟨hM, ‹Nonempty n›, fun s hs hsu ↦ h s hs hsu⟩
  obtain ⟨s, hs, hsu, hzero⟩ := hcut
  let κ₁ := {i : n // i ∉ s}; let κ₂ := {j : n // j ∈ s}
  have hκ₁ : Nonempty κ₁ :=
    let ⟨i, hi⟩ := compl_nonempty_of_ne_univ hsu; ⟨⟨i, Finset.mem_compl.mp hi⟩⟩
  let e : κ₁ ⊕ κ₂ ≃ n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hi : i ∈ s then Sum.inr ⟨i, hi⟩ else Sum.inl ⟨i, hi⟩
      left_inv := fun x ↦ by cases x with | inl x => simp [x.2] | inr x => simp [x.2]
      right_inv := fun i ↦ by by_cases hi : i ∈ s <;> simp [hi] }
  let M : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) R := A.submatrix e e
  have h12 : M.toBlocks₁₂ = 0 := by ext i j; exact hzero i.1 i.2 j.1 j.2
  exact ⟨κ₁, κ₂, hκ₁, ⟨⟨hs.choose, hs.choose_spec⟩⟩, e, M.toBlocks₁₁, M.toBlocks₂₁, M.toBlocks₂₂,
    h12 ▸ (Matrix.fromBlocks_toBlocks M).symm⟩

end PrimitivityAndReducibility

end Irreducibility

/-! ### 2. Spectral abscissa, canonical Perron projection, and spectral dominance -/

section SpectralAbscissa

section Definitions
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **spectral abscissa** of `A : Matrix n n ℝ`: `sSup` of real parts of eigenvalues. -/
noncomputable def spectralAbscissa (A : Matrix n n ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re = r}

/-- Definitional expansion of `PaperLib.Matrix.spectralAbscissa`. -/
theorem spectralAbscissa_def (A : Matrix n n ℝ) :
    spectralAbscissa A =
      sSup {r : ℝ | ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re = r} := by rfl

/-- The complex spectrum of a real square matrix on a finite index type is finite. -/
theorem finite_spectrum_map_ofReal (A : Matrix n n ℝ) :
    (spectrum ℂ (A.map Complex.ofReal)).Finite := by
  rw [show spectrum ℂ (A.map Complex.ofReal) =
    ↑((A.map Complex.ofReal).charpoly.roots.toFinset) from by
      ext μ; simp [Matrix.mem_spectrum_iff_isRoot_charpoly, (Matrix.charpoly_monic _).ne_zero]]
  exact Finset.finite_toSet _

/-- On a nonempty finite index type, the complex spectrum of a real square matrix is nonempty. -/
theorem nonempty_spectrum_map_ofReal [Nonempty n] (A : Matrix n n ℝ) :
    (spectrum ℂ (A.map Complex.ofReal)).Nonempty := by
  let p := (A.map Complex.ofReal).charpoly
  have hcard : 0 < p.roots.card := by
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    exact Fintype.card_pos
  obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  exact ⟨μ, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hμ)⟩

private lemma bddAbove_re_spectrum (A : Matrix n n ℝ) :
    BddAbove {r : ℝ | ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re = r} := by
  rw [show {r : ℝ | ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re = r} =
    Complex.re '' spectrum ℂ (A.map Complex.ofReal) by ext r; simp]
  exact ((finite_spectrum_map_ofReal A).image Complex.re).bddAbove

private lemma mem_spectrum_map_add_smul_one_iff (A : Matrix n n ℝ) (δ : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((A + δ • (1 : Matrix n n ℝ)).map Complex.ofReal) ↔
      μ - (δ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  have hmat : ((A + δ • (1 : Matrix n n ℝ)).map Complex.ofReal) =
      A.map Complex.ofReal + (δ : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmat, spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, sub_smul,
    show μ • (1 : Matrix n n ℂ) - (A.map Complex.ofReal + (δ : ℂ) • 1) =
      (μ • 1 - (δ : ℂ) • 1) - A.map Complex.ofReal by abel]

private lemma mem_spectrum_map_ofReal_of_mulVec {B : Matrix n n ℝ} {r : ℝ} {v : n → ℝ}
    (hv : ∀ i, 0 < v i) [Nonempty n] (hBv : B *ᵥ v = r • v) :
    (r : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let vC : n → ℂ := fun i ↦ (v i : ℂ)
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr
    ⟨vC, fun h ↦ (hv i₀).ne' (by simpa [vC] using congrFun h i₀), ?_⟩
  ext i; simpa [vC, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hBv i)

/-- The spectral abscissa is invariant under transposition. -/
theorem spectralAbscissa_transpose (A : Matrix n n ℝ) :
    spectralAbscissa Aᵀ = spectralAbscissa A := by
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  simp only [spectralAbscissa_def, hmap, Matrix.spectrum_transpose]

/-- Adding `δ • 1` shifts the spectral abscissa by `δ` on any nonempty finite index type. -/
theorem spectralAbscissa_add_smul_one [Nonempty n] (A : Matrix n n ℝ) (δ : ℝ) :
    spectralAbscissa (A + δ • (1 : Matrix n n ℝ)) = spectralAbscissa A + δ := by
  have hne : {r : ℝ | ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re = r}.Nonempty :=
    let ⟨μ, hμ⟩ := nonempty_spectrum_map_ofReal A; ⟨μ.re, μ, hμ, rfl⟩
  have hne_s : {r : ℝ | ∃ μ ∈ spectrum ℂ ((A + δ • (1 : Matrix n n ℝ)).map Complex.ofReal),
      μ.re = r}.Nonempty :=
    let ⟨μ, hμ⟩ := nonempty_spectrum_map_ofReal (A + δ • (1 : Matrix n n ℝ)); ⟨μ.re, μ, hμ, rfl⟩
  refine le_antisymm (csSup_le hne_s fun r ⟨μ, hμ, hr⟩ ↦ ?_) ?_
  · rw [spectralAbscissa_def]
    simpa [← hr] using le_csSup (bddAbove_re_spectrum A)
      ⟨μ - δ, (mem_spectrum_map_add_smul_one_iff A δ μ).mp hμ, rfl⟩
  · have hle : spectralAbscissa A ≤ spectralAbscissa (A + δ • (1 : Matrix n n ℝ)) - δ :=
      csSup_le hne fun r ⟨μ, hμ, hr⟩ ↦ by
        have hb : μ.re + δ ≤ spectralAbscissa (A + δ • (1 : Matrix n n ℝ)) := by
          rw [spectralAbscissa_def]
          simpa using le_csSup (bddAbove_re_spectrum _)
            ⟨μ + δ, by rw [mem_spectrum_map_add_smul_one_iff]; simpa using hμ, rfl⟩
        linarith
    linarith

end Definitions

section CanonicalShift
variable {n : Type*} [Fintype n]

/-- Canonical shift `1 + ∑ i, max (-A i i) 0` ensuring positive diagonal of `A + δ • 1`. -/
def metzlerShiftBound (A : Matrix n n ℝ) : ℝ := 1 + ∑ i : n, max (-A i i) 0

/-- Definitional expansion of `PaperLib.Matrix.metzlerShiftBound`. -/
theorem metzlerShiftBound_def (A : Matrix n n ℝ) :
    metzlerShiftBound A = 1 + ∑ i : n, max (-A i i) 0 := by rfl

/-- Every diagonal entry of `A + metzlerShiftBound A • 1` is strictly positive. -/
theorem lt_add_metzlerShiftBound (A : Matrix n n ℝ) (i : n) :
    0 < A i i + metzlerShiftBound A := by
  rw [metzlerShiftBound_def]
  linarith [(le_max_left (-A i i) 0).trans <|
    Finset.single_le_sum (fun j _ ↦ le_max_right (-A j j) 0) (Finset.mem_univ i)]

variable [DecidableEq n]

/-- The canonical rank-one **Perron projection** of an irreducible Metzler matrix `A`. -/
noncomputable def IsMetzlerIrreducible.perronProjection {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) : Matrix n n ℝ :=
  have := hA.nonempty
  (hA.isIrreducible_add_smul_one (lt_add_metzlerShiftBound A)).perronProjection

/-- Definitional expansion of `PaperLib.Matrix.IsMetzlerIrreducible.perronProjection`. -/
theorem IsMetzlerIrreducible.perronProjection_def {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) :
    hA.perronProjection =
      have := hA.nonempty
      (hA.isIrreducible_add_smul_one (lt_add_metzlerShiftBound A)).perronProjection := by rfl

end CanonicalShift

section PerronFrobeniusMetzler
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For any shift `δ : ℝ` such that `A + δ • 1` is irreducible, the spectral abscissa of a
Metzler-irreducible matrix `A` equals `(A + δ • 1).perronRoot - δ`. -/
theorem IsMetzlerIrreducible.spectralAbscissa_eq_perronRoot_sub {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) {δ : ℝ} (hB : (A + δ • (1 : Matrix n n ℝ)).IsIrreducible) :
    spectralAbscissa A = (A + δ • (1 : Matrix n n ℝ)).perronRoot - δ := by
  have := hA.nonempty
  obtain ⟨r, _, hr_eq, v, _, hv, _, hBv, _, _⟩ := hB.exists_normalized_perron_eigenvectors
  have hmem : ((r - δ : ℝ) : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    have h0 := (mem_spectrum_map_add_smul_one_iff A δ (r : ℂ)).mp
      (mem_spectrum_map_ofReal_of_mulVec hv hBv)
    simpa using h0
  have hlow : r - δ ≤ spectralAbscissa A := le_csSup (bddAbove_re_spectrum A) ⟨_, hmem, rfl⟩
  have hne : {s : ℝ | ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re = s}.Nonempty :=
    let ⟨μ, hμ⟩ := nonempty_spectrum_map_ofReal A; ⟨μ.re, μ, hμ, rfl⟩
  have hhigh : spectralAbscissa A ≤ r - δ := csSup_le hne fun s ⟨μ, hμ, _⟩ ↦ by
    obtain ⟨z, hz, hBz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp
      ((mem_spectrum_map_add_smul_one_iff A δ (μ + δ)).mpr (by simpa using hμ))
    linarith [norm_le_of_mulVec_le_smul hB.nonneg hv hBv.le hz hBz,
      show μ.re + δ ≤ ‖μ + (δ : ℂ)‖ from Complex.re_le_norm (μ + δ)]
  rw [← hr_eq]; exact le_antisymm hhigh hlow

/-- An irreducible Metzler matrix `A` admits strictly positive right and left eigenvectors `v, w`
for `spectralAbscissa A`, normalized by `w ⬝ᵥ v = 1`, with `hA.perronProjection = vecMulVec v w`.
-/
theorem IsMetzlerIrreducible.exists_normalized_eigenvectors {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) :
    ∃ v w : n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      A *ᵥ v = spectralAbscissa A • v ∧ Aᵀ *ᵥ w = spectralAbscissa A • w ∧
      w ⬝ᵥ v = 1 ∧ hA.perronProjection = Matrix.vecMulVec v w := by
  have := hA.nonempty
  have hB := hA.isIrreducible_add_smul_one (lt_add_metzlerShiftBound A)
  obtain ⟨r, _, hr_eq, v, w, hv, hw, hBv, hBw, hwv⟩ := hB.exists_normalized_perron_eigenvectors
  have hs_eq : spectralAbscissa A = r - metzlerShiftBound A := by
    rw [hA.spectralAbscissa_eq_perronRoot_sub hB, hr_eq]
  refine ⟨v, w, hv, hw, ?_, ?_, hwv, ?_⟩
  · rw [hs_eq, sub_smul]
    exact eq_sub_of_add_eq (by simpa [add_mulVec, smul_mulVec, one_mulVec] using hBv)
  · rw [hs_eq, sub_smul]
    exact eq_sub_of_add_eq (by
      simpa [transpose_add, transpose_smul, transpose_one, add_mulVec, smul_mulVec,
        one_mulVec] using hBw)
  · rw [perronProjection_def]; exact (hB.vecMulVec_eq_perronProjection hv hw hBv hBw hwv).symm

/-- The spectral abscissa of an irreducible Metzler matrix lies in its complex spectrum. -/
theorem IsMetzlerIrreducible.spectralAbscissa_mem_spectrum {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) :
    (spectralAbscissa A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  have := hA.nonempty
  obtain ⟨v, _, hv, _, hAv, _, _, _⟩ := hA.exists_normalized_eigenvectors
  exact mem_spectrum_map_ofReal_of_mulVec hv hAv

/-- Strict spectral-abscissa dominance: every complex eigenvalue `μ ≠ s(A)` of an irreducible
Metzler matrix `A` satisfies `μ.re < s(A)`. -/
theorem IsMetzlerIrreducible.re_lt_spectralAbscissa_of_mem_spectrum {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal))
    (hne : μ ≠ (spectralAbscissa A : ℂ)) : μ.re < spectralAbscissa A := by
  have := hA.nonempty
  let δ := metzlerShiftBound A
  have hB := hA.isIrreducible_add_smul_one (lt_add_metzlerShiftBound A)
  obtain ⟨r, _, hr_eq, v, _, hv, _, hBv, _, _⟩ := hB.exists_normalized_perron_eigenvectors
  have hs_eq : spectralAbscissa A = r - δ := by
    rw [hA.spectralAbscissa_eq_perronRoot_sub hB, hr_eq]
  have hne_s : μ + (δ : ℂ) ≠ (r : ℂ) := fun h ↦ by
    apply hne; rw [hs_eq, Complex.ofReal_sub]; exact eq_sub_of_add_eq h
  linarith [(hA.isPrimitive_add_smul_one (lt_add_metzlerShiftBound A)).norm_lt_of_mem_spectrum
    hv hBv ((mem_spectrum_map_add_smul_one_iff A δ (μ + δ)).mpr (by simpa using hμ)) hne_s,
    show μ.re + δ ≤ ‖μ + (δ : ℂ)‖ from Complex.re_le_norm (μ + δ)]

/-- Any pair of strictly positive right and left eigenvectors `(v, w)` of an irreducible Metzler
matrix `A` normalized by `w ⬝ᵥ v = 1` realizes `vecMulVec v w = hA.perronProjection`. -/
theorem IsMetzlerIrreducible.vecMulVec_eq_perronProjection {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) {r₁ r₂ : ℝ} {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = r₁ • v) (hAw : Aᵀ *ᵥ w = r₂ • w) (hwv : w ⬝ᵥ v = 1) :
    Matrix.vecMulVec v w = hA.perronProjection := by
  have := hA.nonempty; let δ := metzlerShiftBound A
  rw [perronProjection_def]
  exact (hA.isIrreducible_add_smul_one (lt_add_metzlerShiftBound A)).vecMulVec_eq_perronProjection
    hv hw (by rw [add_mulVec, smul_mulVec, one_mulVec, hAv, add_smul])
    (by rw [transpose_add, transpose_smul, transpose_one, add_mulVec, smul_mulVec, one_mulVec,
      hAw, add_smul]) hwv

/-- Every entry of `hA.perronProjection` is strictly positive. -/
theorem IsMetzlerIrreducible.perronProjection_pos {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) (i j : n) : 0 < hA.perronProjection i j := by
  have := hA.nonempty; rw [perronProjection_def]
  exact (hA.isIrreducible_add_smul_one (lt_add_metzlerShiftBound A)).perronProjection_pos i j

/-- The spectral Perron projection is idempotent: `P * P = P`. -/
@[simp, grind =]
theorem IsMetzlerIrreducible.perronProjection_mul_self {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) :
    hA.perronProjection * hA.perronProjection = hA.perronProjection := by
  have := hA.nonempty; rw [perronProjection_def]
  exact (hA.isIrreducible_add_smul_one (lt_add_metzlerShiftBound A)).perronProjection_mul_self

/-- Left multiplication of `A` by `hA.perronProjection` scales by `spectralAbscissa A`. -/
@[simp, grind =]
theorem IsMetzlerIrreducible.mul_perronProjection {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) :
    A * hA.perronProjection = spectralAbscissa A • hA.perronProjection := by
  obtain ⟨v, w, _, _, hAv, _, _, hP⟩ := hA.exists_normalized_eigenvectors
  rw [hP, mul_vecMulVec, hAv, smul_vecMulVec]

/-- Right multiplication of `A` by `hA.perronProjection` scales by `spectralAbscissa A`. -/
@[simp, grind =]
theorem IsMetzlerIrreducible.perronProjection_mul {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) :
    hA.perronProjection * A = spectralAbscissa A • hA.perronProjection := by
  obtain ⟨v, w, _, _, _, hAw, _, hP⟩ := hA.exists_normalized_eigenvectors
  rw [hP, vecMulVec_mul, show w ᵥ* A = spectralAbscissa A • w by rwa [← mulVec_transpose],
    vecMulVec_smul]

/-- Transposing the spectral Perron projection of `A` yields that of `Aᵀ`. -/
@[simp, grind =]
theorem IsMetzlerIrreducible.transpose_perronProjection {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) :
    hA.perronProjectionᵀ = hA.transpose.perronProjection := by
  obtain ⟨v, w, hv, hw, hAv, hAw, hwv, hP⟩ := hA.exists_normalized_eigenvectors
  rw [hP, transpose_vecMulVec]
  exact hA.transpose.vecMulVec_eq_perronProjection hw hv hAw (by rwa [transpose_transpose])
    (by rwa [dotProduct_comm])

/-- For any nonzero nonnegative vector `x`, `hA.perronProjection *ᵥ x` is strictly positive. -/
theorem IsMetzlerIrreducible.perronProjection_mulVec_pos {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) {x : n → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0) (i : n) :
    0 < (hA.perronProjection *ᵥ x) i :=
  Matrix.mulVec_pos hA.perronProjection_pos hx hx0 i

end PerronFrobeniusMetzler

end SpectralAbscissa

/-! ### 3. Semigroup shifts, ODE solutions, and continuous-time exponential identifiability -/

section ExponentialIdentifiability
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Shifting a matrix by a scalar multiple of the identity factors out a scalar exponential:
`exp (t • (A + δ • 1)) = Real.exp (t * δ) • exp (t • A)`. -/
theorem exp_smul_add_smul_one (A : Matrix n n ℝ) (t δ : ℝ) :
    NormedSpace.exp (t • (A + δ • (1 : Matrix n n ℝ))) =
      Real.exp (t * δ) • NormedSpace.exp (t • A) := by
  have hcomm : Commute (t • A) ((t * δ) • (1 : Matrix n n ℝ)) :=
    (Commute.one_right (t • A)).smul_right (t * δ)
  rw [smul_add, smul_smul, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, Matrix.mul_smul,
    Matrix.mul_one]

/-- Uniqueness of solutions to the linear ODE `x' = A *ᵥ x` on `[0, τ]` (`0 < τ`): any solution
starting at `x 0 = x₀` equals `t ↦ NormedSpace.exp (t • A) *ᵥ x₀` on `[0, τ]`. -/
theorem eq_exp_smul_mulVec_of_hasDerivWithinAt {A : Matrix n n ℝ} {τ : ℝ} (hτ : 0 < τ)
    {x : ℝ → n → ℝ} {x₀ : n → ℝ} (hx0 : x 0 = x₀)
    (hode : ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt x (A *ᵥ x t) (Set.Icc 0 τ) t) :
    ∀ t ∈ Set.Icc 0 τ, x t = NormedSpace.exp (t • A) *ᵥ x₀ := by
  intro t ht
  have hderiv_coord (i : n) (s : ℝ) (hs : s ∈ Set.Icc 0 τ) :
      HasDerivWithinAt (fun u ↦ (NormedSpace.exp ((-u) • A) *ᵥ x u) i) 0 (Set.Icc 0 τ) s := by
    have hcomp (j : n) : HasDerivWithinAt (fun u ↦ NormedSpace.exp ((-u) • A) i j)
        (-(NormedSpace.exp ((-s) • A) * A) i j) (Set.Icc 0 τ) s := by
      have h := HasDerivAt.comp s (hasDerivAt_exp_smul_const_apply A (-s) i j) (hasDerivAt_id s).neg
      convert h.hasDerivWithinAt (s := Set.Icc 0 τ) using 1
      · ext u; simp [neg_smul]
      · ring
    have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun j _ ↦
      (hcomp j).mul ((hasDerivWithinAt_pi.mp (hode s hs)) j)
    convert hsum using 1
    · ext u; simp [mulVec, dotProduct]
    · rw [eq_comm, Finset.sum_add_distrib, show (∑ j : n, -(NormedSpace.exp ((-s) • A) * A) i j *
        x s j) = -((NormedSpace.exp ((-s) • A) * A) *ᵥ x s) i by
          simp [mulVec, dotProduct, Finset.sum_neg_distrib],
        show (∑ j : n, NormedSpace.exp ((-s) • A) i j * (A *ᵥ x s) j) =
          (NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ x s)) i from rfl, mulVec_mulVec, neg_add_cancel]
  have hconst : NormedSpace.exp ((-t) • A) *ᵥ x t = x₀ := by
    ext i
    have hdw : ∀ s ∈ Set.Ico 0 τ,
        derivWithin (fun u ↦ (NormedSpace.exp ((-u) • A) *ᵥ x u) i) (Set.Icc 0 τ) s = 0 :=
      fun s hs ↦ (hderiv_coord i s (Set.Ico_subset_Icc_self hs)).derivWithin
        (uniqueDiffOn_Icc hτ s (Set.Ico_subset_Icc_self hs))
    simpa [hx0, NormedSpace.exp_zero] using constant_of_derivWithin_zero
      (fun s hs ↦ (hderiv_coord i s hs).differentiableWithinAt) hdw t ht
  have hinv : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left t |>.smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc x t = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) *ᵥ x t := by
        rw [hinv, one_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ (NormedSpace.exp ((-t) • A) *ᵥ x t) := by rw [← mulVec_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ x₀ := by rw [hconst]

/-- An eigenvector `v` of `A` with eigenvalue `r` satisfies
`NormedSpace.exp (t • A) *ᵥ v = Real.exp (t * r) • v` for all `t : ℝ`. -/
theorem exp_smul_mulVec_of_mulVec_eq_smul {A : Matrix n n ℝ} {v : n → ℝ} {r : ℝ}
    (hAv : A *ᵥ v = r • v) (t : ℝ) :
    NormedSpace.exp (t • A) *ᵥ v = Real.exp (t * r) • v := by
  have hpos : ∀ {M : Matrix n n ℝ} {μ τ : ℝ}, M *ᵥ v = μ • v → 0 < τ →
      NormedSpace.exp (τ • M) *ᵥ v = Real.exp (τ * μ) • v := fun {M μ τ} hMv hτ ↦ by
    refine (eq_exp_smul_mulVec_of_hasDerivWithinAt hτ (x := fun u ↦ Real.exp (u * μ) • v)
      (by simp) (fun u _ ↦ ?_) τ ⟨hτ.le, le_rfl⟩).symm
    rw [hasDerivWithinAt_pi]; intro i
    rw [show (M *ᵥ (Real.exp (u * μ) • v)) i = (Real.exp (u * μ) * μ) * v i by
      rw [mulVec_smul, hMv, smul_smul, Pi.smul_apply, smul_eq_mul]]
    exact (((Real.hasDerivAt_exp _).comp u (by simpa using (hasDerivAt_id u).mul_const μ)).mul_const
      (v i)).hasDerivWithinAt
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnegA : (-A) *ᵥ v = (-r) • v := by simp [neg_mulVec, hAv, neg_smul]
    simpa [neg_smul, smul_neg, neg_mul, mul_neg] using hpos hnegA (neg_pos.mpr ht)
  · simp [NormedSpace.exp_zero]
  · exact hpos hAv ht

private noncomputable def toEndCLM : Matrix n n ℝ ≃ₐ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext x i; change ((Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap)) x) i = _; simp
  map_mul' A B := by ext x i; change (Matrix.toLin' (A * B) x) i = _; rw [Matrix.toLin'_mul]; rfl
  map_add' A B := by ext x i; change (Matrix.toLin' (A + B) x) i = _; simp
  commutes' c := by
    ext x i; change (Matrix.toLin' (algebraMap ℝ (Matrix n n ℝ) c) x) i = _
    simp [Algebra.algebraMap_eq_smul_one]

private lemma toEndCLM_map_exp (A : Matrix n n ℝ) :
    toEndCLM (NormedSpace.exp A) = NormedSpace.exp (toEndCLM A) := by
  have hcont : Continuous (toEndCLM (n := n)).symm := by
    refine continuous_matrix fun i j ↦ ?_
    rw [show (fun T : (n → ℝ) →L[ℝ] (n → ℝ) ↦ (toEndCLM (n := n)).symm T i j) =
      fun T ↦ T (Pi.single j 1) i from funext fun T ↦ by
        have ha : toEndCLM ((toEndCLM (n := n)).symm T) (Pi.single j 1) i =
            ((toEndCLM (n := n)).symm T) i j := by
          change (((toEndCLM (n := n)).symm T) *ᵥ Pi.single j 1) i = _
          rw [Matrix.mulVec_single_one]; rfl
        rw [← ha, AlgEquiv.apply_symm_apply]]
    exact (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (n → ℝ) (Pi.single j 1)).continuous
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]; dsimp only
  have hsum_end : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (toEndCLM A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM A)
  have hhas_mat : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k)
      ((toEndCLM (n := n)).symm (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (toEndCLM A) ^ k)) := by
    simpa [Function.comp_def, map_smul, map_pow] using
      hsum_end.hasSum.map (toEndCLM (n := n)).symm.toAddMonoidHom hcont
  rw [hhas_mat.tsum_eq, AlgEquiv.apply_symm_apply]

private lemma analyticOnNhd_dotProduct_exp_smul_mulVec (A : Matrix n n ℝ) (x₀ y₀ : n → ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ y₀ ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) Set.univ := by
  let L : ((n → ℝ) →L[ℝ] (n → ℝ)) →L[ℝ] ℝ :=
    { toFun := fun T ↦ y₀ ⬝ᵥ T x₀, map_add' := fun _ _ ↦ by simp [dotProduct_add],
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul],
      cont := continuous_const.dotProduct (ContinuousLinearMap.apply ℝ (n → ℝ) x₀).continuous }
  let S : ℝ →L[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (toEndCLM A)
  rw [show (fun t : ℝ ↦ y₀ ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) = fun t ↦ L (NormedSpace.exp (S t))
    from funext fun t ↦ by
      have heval : toEndCLM (NormedSpace.exp (t • A)) x₀ = NormedSpace.exp (t • A) *ᵥ x₀ := rfl
      simp only [L, S, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, ← map_smul, ← toEndCLM_map_exp,
        heval]]
  exact fun t _ ↦ (L.analyticAt _).comp ((NormedSpace.exp_analytic (S t)).comp (S.analyticAt t))

private lemma iteratedDeriv_dotProduct_exp_smul_mulVec (B : Matrix n n ℝ) (x₀ y₀ : n → ℝ)
    (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun u : ℝ ↦ y₀ ⬝ᵥ (NormedSpace.exp (u • B) *ᵥ x₀)) t =
      y₀ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ ((B ^ m) *ᵥ x₀)) := by
  induction m generalizing x₀ t with
  | zero => simp
  | succ m ih =>
    have hderiv_1 (x₁ : n → ℝ) :
        deriv (fun u : ℝ ↦ y₀ ⬝ᵥ (NormedSpace.exp (u • B) *ᵥ x₁)) =
          fun s : ℝ ↦ y₀ ⬝ᵥ (NormedSpace.exp (s • B) *ᵥ (B *ᵥ x₁)) := funext fun s ↦ by
      have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.sum (u := Finset.univ) fun j _ ↦
          ((hasDerivAt_exp_smul_const_apply B s i j).mul_const (x₁ j)).const_mul (y₀ i)
      refine HasDerivAt.deriv (𝕜 := ℝ) ?_
      convert hsum using 1
      · ext u; simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_apply]
      · rw [mulVec_mulVec]; simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [iteratedDeriv_succ', hderiv_1 x₀, ih (B *ᵥ x₀) t, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, ← pow_succ, ← mulVec_mulVec]

/-- **Continuous-time exponential identifiability**: if an irreducible Metzler ODE `x' = A *ᵥ x` on
`[0, τ]` (`τ > 0`) starts at a nonzero nonnegative state `x₀` and its observation `y₀ ⬝ᵥ x t`
against a nonzero nonnegative vector `y₀` matches `χ₁ * Real.exp (χ₂ * t)` (`χ₁ > 0`) on `[0, τ]`,
then `χ₂ = spectralAbscissa A`, `χ₁ = y₀ ⬝ᵥ (hA.perronProjection *ᵥ x₀)`, the identity extends to
all `t : ℝ`, and `xStar := hA.perronProjection *ᵥ x₀` is a strictly positive `χ₂`-eigenvector. -/
theorem IsMetzlerIrreducible.eq_spectralAbscissa_of_hasDerivWithinAt_eq {A : Matrix n n ℝ}
    (hA : IsMetzlerIrreducible A) {τ : ℝ} (hτ : 0 < τ) {x : ℝ → n → ℝ} {x₀ : n → ℝ}
    (hx0 : x 0 = x₀)
    (hode : ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt x (A *ᵥ x t) (Set.Icc 0 τ) t)
    (hx₀_nn : 0 ≤ x₀) (hx₀_ne : x₀ ≠ 0) {y₀ : n → ℝ} (hy₀_nn : 0 ≤ y₀) (hy₀_ne : y₀ ≠ 0)
    {χ₁ χ₂ : ℝ} (hχ₁ : 0 < χ₁)
    (hobs : ∀ t ∈ Set.Icc 0 τ, y₀ ⬝ᵥ x t = χ₁ * Real.exp (χ₂ * t)) :
    χ₂ = spectralAbscissa A ∧ χ₁ = y₀ ⬝ᵥ (hA.perronProjection *ᵥ x₀) ∧
      (∀ t : ℝ, y₀ ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ x₀) = χ₁ * Real.exp (χ₂ * t)) ∧
      (let xStar := hA.perronProjection *ᵥ x₀;
        (∀ i, 0 < xStar i) ∧ A *ᵥ xStar = χ₂ • xStar ∧ y₀ ⬝ᵥ xStar = χ₁ ∧
          ∀ t : ℝ, y₀ ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ xStar) = χ₁ * Real.exp (χ₂ * t)) := by
  have := hA.nonempty; have hsol := eq_exp_smul_mulVec_of_hasDerivWithinAt hτ hx0 hode
  let δ : ℝ := 1 + max (∑ i : n, max (-A i i) 0) (-χ₂)
  have hδ_diag (i : n) : 0 < A i i + δ := by
    have ht : -A i i ≤ ∑ j : n, max (-A j j) 0 := (le_max_left (-A i i) 0).trans <|
      Finset.single_le_sum (fun j _ ↦ le_max_right (-A j j) 0) (Finset.mem_univ i)
    linarith [le_max_left (∑ j : n, max (-A j j) 0) (-χ₂)]
  have hδ_chi : 0 < χ₂ + δ := by linarith [le_max_right (∑ j : n, max (-A j j) 0) (-χ₂)]
  let B : Matrix n n ℝ := A + δ • (1 : Matrix n n ℝ)
  have hB_irr := hA.isIrreducible_add_smul_one hδ_diag
  let r : ℝ := B.perronRoot
  have hr_pos : 0 < r := perronRoot_pos_of_isIrreducible hB_irr
  have hs_eq : spectralAbscissa A = r - δ := hA.spectralAbscissa_eq_perronRoot_sub hB_irr
  let t₀ : ℝ := τ / 2; have ht₀_mem : t₀ ∈ Set.Ioo 0 τ := ⟨half_pos hτ, half_lt_self hτ⟩
  have hev : (fun t : ℝ ↦ y₀ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x₀)) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ χ₁ * Real.exp ((χ₂ + δ) * t) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht₀_mem] with t ht
    have ht' := Set.Ioo_subset_Icc_self ht
    rw [exp_smul_add_smul_one, smul_mulVec, dotProduct_smul, smul_eq_mul, ← hsol t ht',
      hobs t ht', mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hscaled (m : ℕ) : y₀ ⬝ᵥ (NormedSpace.exp (t₀ • B) *ᵥ (((r⁻¹ • B) ^ m) *ᵥ x₀)) =
      (χ₁ * Real.exp ((χ₂ + δ) * t₀)) * ((χ₂ + δ) / r) ^ m := by
    have h := hev.iteratedDeriv_eq m
    rw [iteratedDeriv_dotProduct_exp_smul_mulVec, iteratedDeriv_const_mul_field,
      iteratedDeriv_exp_const_mul] at h
    rw [smul_pow, smul_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul, h, div_pow, inv_pow]; ring
  have hP_eq : hB_irr.perronProjection = hA.perronProjection := by
    obtain ⟨v, w, hv, hw, hAv, hAw, hwv, hP⟩ := hA.exists_normalized_eigenvectors
    rw [hP]
    exact (hB_irr.vecMulVec_eq_perronProjection hv hw
      (by rw [add_mulVec, smul_mulVec, one_mulVec, hAv, ← add_smul])
      (by rw [transpose_add, transpose_smul, transpose_one, add_mulVec, smul_mulVec, one_mulVec,
        hAw, ← add_smul]) hwv).symm
  let xStar : n → ℝ := hA.perronProjection *ᵥ x₀
  have hxStar_pos : ∀ i, 0 < xStar i := hA.perronProjection_mulVec_pos hx₀_nn hx₀_ne
  have hxStar_eig_A : A *ᵥ xStar = spectralAbscissa A • xStar := by
    simp only [xStar, mulVec_mulVec, hA.mul_perronProjection, smul_mulVec]
  have hL_val : y₀ ⬝ᵥ (NormedSpace.exp (t₀ • B) *ᵥ (hA.perronProjection *ᵥ x₀)) =
      Real.exp (t₀ * r) * (y₀ ⬝ᵥ xStar) := by
    have hB_eig : B *ᵥ xStar = r • xStar := by
      simp [B, add_mulVec, smul_mulVec, one_mulVec, hxStar_eig_A, ← add_smul,
        show spectralAbscissa A + δ = r by linarith]
    change y₀ ⬝ᵥ (NormedSpace.exp (t₀ • B) *ᵥ xStar) = _
    rw [exp_smul_mulVec_of_mulVec_eq_smul hB_eig t₀, dotProduct_smul, smul_eq_mul]
  have hyx_pos : 0 < y₀ ⬝ᵥ xStar := let ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy₀_ne
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hy₀_nn i) (hxStar_pos i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos ((hy₀_nn i₀).lt_of_ne' hi₀) (hxStar_pos i₀)⟩
  let c : ℝ := χ₁ * Real.exp ((χ₂ + δ) * t₀)
  let q : ℝ := (χ₂ + δ) / r; let L : ℝ := Real.exp (t₀ * r) * (y₀ ⬝ᵥ xStar)
  have hlim_rhs : Tendsto (fun m : ℕ ↦ c * q ^ m) atTop (𝓝 L) := by
    have hpow := (hA.isPrimitive_add_smul_one hδ_diag).tendsto_pow_perronRoot_inv_smul
    rw [hP_eq] at hpow
    have hdot : Tendsto
        (fun m : ℕ ↦ y₀ ⬝ᵥ (NormedSpace.exp (t₀ • B) *ᵥ (((r⁻¹ • B) ^ m) *ᵥ x₀))) atTop
        (𝓝 (y₀ ⬝ᵥ (NormedSpace.exp (t₀ • B) *ᵥ (hA.perronProjection *ᵥ x₀)))) :=
      ((Continuous.dotProduct continuous_const continuous_id).tendsto _).comp <|
        ((continuous_const.matrix_mulVec continuous_id).tendsto _).comp <|
          ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hpow
    rw [hL_val] at hdot; exact hdot.congr hscaled
  have hq_eq : q = 1 := by
    rcases lt_trichotomy q 1 with hlt | heq | hgt
    · have h0 : Tendsto (fun m : ℕ ↦ c * q ^ m) atTop (𝓝 0) := by
        simpa [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hδ_chi hr_pos).le hlt).const_mul c
      linarith [tendsto_nhds_unique hlim_rhs h0, mul_pos (Real.exp_pos (t₀ * r)) hyx_pos]
    · exact heq
    · exact False.elim (not_tendsto_atTop_of_tendsto_nhds hlim_rhs
        ((tendsto_pow_atTop_atTop_of_one_lt hgt).const_mul_atTop (mul_pos hχ₁ (Real.exp_pos _))))
  have hchi2 : χ₂ = spectralAbscissa A := by
    have hqr : χ₂ + δ = r := (div_eq_one_iff_eq hr_pos.ne').mp hq_eq; linarith
  have hchi1 : χ₁ = y₀ ⬝ᵥ xStar := by
    have hc_eq : c = L := by simpa [hq_eq] using hlim_rhs
    have hexp_eq : Real.exp ((χ₂ + δ) * t₀) = Real.exp (t₀ * r) := by
      congr 1; rw [show χ₂ + δ = r by linarith, mul_comm]
    dsimp only [c, L] at hc_eq
    rw [hexp_eq, mul_comm (Real.exp (t₀ * r)) (y₀ ⬝ᵥ xStar)] at hc_eq
    exact mul_right_cancel₀ (Real.exp_pos (t₀ * r)).ne' hc_eq
  have hall_t : ∀ t : ℝ, y₀ ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ x₀) = χ₁ * Real.exp (χ₂ * t) := by
    have hg : AnalyticOnNhd ℝ (fun t : ℝ ↦ χ₁ * Real.exp (χ₂ * t)) Set.univ := fun t _ ↦
      analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))
    have hev_A : (fun t : ℝ ↦ y₀ ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) =ᶠ[𝓝 t₀]
        fun t : ℝ ↦ χ₁ * Real.exp (χ₂ * t) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht₀_mem] with t ht
      rw [← hsol t (Set.Ioo_subset_Icc_self ht), hobs t (Set.Ioo_subset_Icc_self ht)]
    exact congrFun ((analyticOnNhd_dotProduct_exp_smul_mulVec A x₀ y₀).eq_of_eventuallyEq hg hev_A)
  have hxStar_eig : A *ᵥ xStar = χ₂ • xStar := by rwa [hchi2]
  exact ⟨hchi2, hchi1, hall_t, hxStar_pos, hxStar_eig, hchi1.symm, fun t ↦ by
    rw [exp_smul_mulVec_of_mulVec_eq_smul hxStar_eig t, dotProduct_smul, smul_eq_mul, ← hchi1,
      mul_comm t χ₂, mul_comm _ χ₁]⟩

end ExponentialIdentifiability

/-! ### 4. Concrete `Fin 2` witnesses -/

section Witnesses

private lemma fin_two_ne_zero_of_fst {v : Fin 2 → ℝ} (h : v 0 ≠ 0) : v ≠ 0 :=
  fun hz ↦ h (congrFun hz 0)

/-- Positive witness: `![![-2, 1], ![3, 0]]` is Metzler-irreducible. -/
private theorem isMetzlerIrreducible_fin_two_witness :
    IsMetzlerIrreducible (Matrix.of ![![(-2 : ℝ), 1], ![3, 0]]) := by
  refine ⟨fun i j hij ↦ ?_, inferInstance, fun s hs hsu ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · exfalso; apply hsu; ext x; fin_cases x <;> simp [h0, h1]
    · exact ⟨1, h1, 0, h0, by norm_num⟩
    · exact ⟨0, h0, 1, h1, by norm_num⟩
    · exfalso; obtain ⟨x, hx⟩ := hs; fin_cases x <;> contradiction

/-- `![![-2, 1], ![3, 0]]` is not entrywise nonnegative (diagonal entry `-2 < 0`). -/
private theorem not_isEntrywiseNonneg_fin_two_witness :
    ¬ (Matrix.of ![![(-2 : ℝ), 1], ![3, 0]]).IsEntrywiseNonneg := fun h ↦ by
  linarith [show (0 : ℝ) ≤ -2 by simpa using h 0 0]

/-- The spectral abscissa of `![![-2, 1], ![3, 0]]` equals `1`. -/
private theorem spectralAbscissa_fin_two_witness :
    spectralAbscissa (Matrix.of ![![(-2 : ℝ), 1], ![3, 0]]) = 1 := by
  let A := Matrix.of ![![(-2 : ℝ), 1], ![3, 0]]
  have hB := isMetzlerIrreducible_fin_two_witness.isIrreducible_add_smul_one
    (δ := 3) fun i ↦ by fin_cases i <;> norm_num [A]
  have hBv : (A + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![(1 : ℝ), 3] =
      (4 : ℝ) • ![(1 : ℝ), 3] := by
    ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  rw [isMetzlerIrreducible_fin_two_witness.spectralAbscissa_eq_perronRoot_sub hB,
    perronRoot_eq_of_isIrreducible_mulVec hB (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) hBv]
  norm_num

/-- The spectral Perron projection of `![![-2, 1], ![3, 0]]` is
`![![1 / 4, 1 / 4], ![3 / 4, 3 / 4]]`. -/
private theorem perronProjection_fin_two_witness :
    isMetzlerIrreducible_fin_two_witness.perronProjection =
      Matrix.of ![![(1 / 4 : ℝ), 1 / 4], ![3 / 4, 3 / 4]] := by
  let A := Matrix.of ![![(-2 : ℝ), 1], ![3, 0]]
  let v : Fin 2 → ℝ := ![1, 3]; let w : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have hAv : A *ᵥ v = (1 : ℝ) • v := by
    ext i; fin_cases i <;> norm_num [A, v, mulVec, dotProduct, Fin.sum_univ_two]
  have hAw : Aᵀ *ᵥ w = (1 : ℝ) • w := by
    ext i; fin_cases i <;> norm_num [A, w, mulVec, dotProduct, Fin.sum_univ_two]
  rw [← isMetzlerIrreducible_fin_two_witness.vecMulVec_eq_perronProjection
    (fun i ↦ by fin_cases i <;> norm_num [v]) (fun i ↦ by fin_cases i <;> norm_num [w]) hAv hAw
    (by norm_num [v, w, dotProduct, Fin.sum_univ_two])]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [v, w, vecMulVec]

/-- Joint non-vacuity witness for continuous-time exponential identifiability on
`![![-2, 1], ![3, 0]]`. -/
theorem exists_hasDerivWithinAt_eq_spectralAbscissa_fin_two :
    let A := Matrix.of ![![(-2 : ℝ), 1], ![3, 0]]
    ∃ (hA : IsMetzlerIrreducible A) (x : ℝ → Fin 2 → ℝ) (x₀ y₀ : Fin 2 → ℝ),
      x 0 = x₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt x (A *ᵥ x t) (Set.Icc 0 1) t) ∧
      0 ≤ x₀ ∧ x₀ ≠ 0 ∧ 0 ≤ y₀ ∧ y₀ ≠ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, y₀ ⬝ᵥ x t = 4 * Real.exp (1 * t)) ∧
      (1 : ℝ) = spectralAbscissa A ∧ (4 : ℝ) = y₀ ⬝ᵥ (hA.perronProjection *ᵥ x₀) := by
  let A := Matrix.of ![![(-2 : ℝ), 1], ![3, 0]]
  let x : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp t • ![1, 3]
  let x₀ : Fin 2 → ℝ := ![1, 3]; let y₀ : Fin 2 → ℝ := ![1, 1]
  have hx0 : x 0 = x₀ := by ext i; fin_cases i <;> simp [x, x₀]
  have hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt x (A *ᵥ x t) (Set.Icc 0 1) t := by
    intro t _; rw [hasDerivWithinAt_pi]; intro i
    rw [show (A *ᵥ x t) i = Real.exp t * x₀ i by
      fin_cases i <;> simp [A, x, x₀, mulVec, dotProduct, Fin.sum_univ_two] <;> ring]
    exact ((Real.hasDerivAt_exp t).mul_const (x₀ i)).hasDerivWithinAt
  have hx₀_nn : 0 ≤ x₀ := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hy₀_nn : 0 ≤ y₀ := fun i ↦ by fin_cases i <;> norm_num [y₀]
  have hobs : ∀ t ∈ Set.Icc (0 : ℝ) 1, y₀ ⬝ᵥ x t = 4 * Real.exp (1 * t) := fun t _ ↦ by
    simp [x, y₀, dotProduct, Fin.sum_univ_two]; ring
  obtain ⟨hchi2, hchi1, _, _⟩ :=
    isMetzlerIrreducible_fin_two_witness.eq_spectralAbscissa_of_hasDerivWithinAt_eq
      zero_lt_one hx0 hode hx₀_nn (fin_two_ne_zero_of_fst (by norm_num [x₀]))
      hy₀_nn (fin_two_ne_zero_of_fst (by norm_num [y₀])) (by norm_num) hobs
  exact ⟨isMetzlerIrreducible_fin_two_witness, x, x₀, y₀, hx0, hode, hx₀_nn,
    fin_two_ne_zero_of_fst (by norm_num [x₀]), hy₀_nn, fin_two_ne_zero_of_fst (by norm_num [y₀]),
    hobs, hchi2, hchi1⟩

/-- The diagonal matrix `![![1, 0], ![0, 2]]` is Metzler. -/
private theorem isMetzler_fin_two_diag_witness :
    (Matrix.of ![![(1 : ℝ), 0], ![0, 2]]).IsMetzler := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Sharpness witness: `![![1, 0], ![0, 2]]` is Metzler but not Metzler-irreducible. -/
private theorem not_isMetzlerIrreducible_fin_two_diag_witness :
    ¬ IsMetzlerIrreducible (Matrix.of ![![(1 : ℝ), 0], ![0, 2]]) := by
  intro h
  have hs_univ : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ Finset.univ := fun hu ↦ by
    have h1 : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Finset (Fin 2)) := hu ▸ Finset.mem_univ 1; simp at h1
  obtain ⟨i, hi, j, hj, hij⟩ := h.2.2 {0} ⟨0, Finset.mem_singleton_self 0⟩ hs_univ
  fin_cases i <;> fin_cases j <;> simp at hi hj hij

/-- The spectral abscissa of `![![1, 0], ![0, 2]]` equals `2`. -/
private theorem spectralAbscissa_fin_two_diag_witness :
    spectralAbscissa (Matrix.of ![![(1 : ℝ), 0], ![0, 2]]) = 2 := by
  let D := Matrix.of ![![(1 : ℝ), 0], ![0, 2]]
  have hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ (D.map Complex.ofReal) ↔ μ = 1 ∨ μ = 2 := fun μ ↦ by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, show μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D.map Complex.ofReal =
        Matrix.diagonal ![μ - 1, μ - 2] by ext i j; fin_cases i <;> fin_cases j <;> simp [D],
      Matrix.det_diagonal, Fin.prod_univ_two]
    simp [sub_eq_zero]
  have hset : {r : ℝ | ∃ μ ∈ spectrum ℂ (D.map Complex.ofReal), μ.re = r} = {1, 2} := by
    ext r; simp only [Set.mem_ofPred_eq, hspec, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨μ, h, hr⟩ ↦ by rcases h with rfl | rfl <;> simp [← hr], fun h ↦ ?_⟩
    cases h with
    | inl h => subst h; exact ⟨1, Or.inl rfl, rfl⟩
    | inr h => subst h; exact ⟨2, Or.inr rfl, rfl⟩
  rw [spectralAbscissa_def, hset]
  refine le_antisymm (csSup_le (by simp) fun r h ↦ by rcases h with rfl | rfl <;> norm_num)
    (le_csSup (by simp [Set.Finite.bddAbove]) (by simp))

/-- Sharpness witness for irreducibility in exponential identifiability: on the reducible Metzler
matrix `D = ![![1, 0], ![0, 2]]`, `x(t) = ![Real.exp t, 0]` observed against `y₀ = ![1, 0]`
satisfies `y₀ ⬝ᵥ x(t) = 1 * Real.exp (1 * t)` even though `1 ≠ 2 = spectralAbscissa D`. -/
theorem exists_hasDerivWithinAt_ne_spectralAbscissa_fin_two_diag :
    let D := Matrix.of ![![(1 : ℝ), 0], ![0, 2]]
    D.IsMetzler ∧ ¬ IsMetzlerIrreducible D ∧
      ∃ (x : ℝ → Fin 2 → ℝ) (x₀ y₀ : Fin 2 → ℝ),
        x 0 = x₀ ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt x (D *ᵥ x t) (Set.Icc 0 1) t) ∧
        0 ≤ x₀ ∧ x₀ ≠ 0 ∧ 0 ≤ y₀ ∧ y₀ ≠ 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, y₀ ⬝ᵥ x t = 1 * Real.exp (1 * t)) ∧
        (1 : ℝ) ≠ spectralAbscissa D := by
  let D := Matrix.of ![![(1 : ℝ), 0], ![0, 2]]
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp t, 0]
  let x₀ : Fin 2 → ℝ := ![1, 0]; let y₀ : Fin 2 → ℝ := ![1, 0]
  refine ⟨isMetzler_fin_two_diag_witness, not_isMetzlerIrreducible_fin_two_diag_witness,
    x, x₀, y₀, by ext i; fin_cases i <;> simp [x, x₀], ?_, fun i ↦ by fin_cases i <;> norm_num [x₀],
    fin_two_ne_zero_of_fst (by norm_num [x₀]), fun i ↦ by fin_cases i <;> norm_num [y₀],
    fin_two_ne_zero_of_fst (by norm_num [y₀]),
    fun t _ ↦ by simp [x, y₀, dotProduct, Fin.sum_univ_two],
    by rw [spectralAbscissa_fin_two_diag_witness]; norm_num⟩
  intro t _
  have h0 : (D *ᵥ x t) 0 = Real.exp t := by simp [D, x, mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (D *ᵥ x t) 1 = 0 := by simp [D, x, mulVec, dotProduct, Fin.sum_univ_two]
  rw [hasDerivWithinAt_pi, Fin.forall_fin_two]
  exact ⟨by rw [h0]; exact (Real.hasDerivAt_exp t).hasDerivWithinAt,
    by rw [h1]; exact hasDerivWithinAt_const t (Set.Icc 0 1) (0 : ℝ)⟩

end Witnesses

end PaperLib.Matrix
