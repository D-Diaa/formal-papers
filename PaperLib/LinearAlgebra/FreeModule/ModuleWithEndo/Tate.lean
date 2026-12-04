/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Graded

import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.JordanChevalley
import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Semisimplicity
import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Unipotent

/-!
# Tate and Good Graded Modules with Endomorphism and Graded Kronecker Semisimplicity

This module formalizes the graded Kronecker tensor semisimplicity converse and the theory of Tate,
pure weight-zero Tate, and good $\mathbb{Z}$-graded modules equipped with degree-preserving linear
endomorphisms over a field $K$ with nonzero Tate parameter $q \in K^\times$:
1. Sharp graded Kronecker tensor semisimplicity converses over arbitrary fields and over
   algebraically closed fields
   (`PaperLib.GradedModuleWithEndo.isSemisimpleGraded_kroneckerTensorObj_iff`,
   `PaperLib.GradedModuleWithEndo.isSemisimpleGraded_kroneckerTensorObj_iff_of_isAlgClosed`).
2. Tate graded objects (`PaperLib.GradedModuleWithEndo.IsTate`), automatic degreewise
   semisimplicity, and closure under degree shifts, binary and finite indexed graded direct sums,
   and bounded-support graded Kronecker tensor products
   (`PaperLib.GradedModuleWithEndo.IsTate.kroneckerTensorObj`).
3. Pure weight-zero Tate spectrum (`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum`), automatic
   degreewise bijectivity of distinguished endomorphisms
   (`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum.bijective_piece`), and closure under binary
   and finite indexed graded direct sums, even degree shifts paired with inverse Tate twists
   (`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum.shift_two_mul_twist`), and bounded-support
   graded Kronecker tensor products
   (`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum.kroneckerTensorObj`).
4. Good graded objects (`PaperLib.GradedModuleWithEndo.IsGoodGraded`), implications to bounded
   support, pure weight-zero Tate spectrum, evenness, Tate structure, and degreewise
   semisimplicity, the scalar-action characterization
   (`PaperLib.GradedModuleWithEndo.isGoodGraded_iff_scalar`), closure under direct sums, twisted
   even shifts, and graded Kronecker tensor products, the sharp good graded Kronecker converse
   (`PaperLib.GradedModuleWithEndo.isGoodGraded_kroneckerTensorObj_iff`), and non-vacuity and
   separation witnesses on single-degree concentrations of `ModuleWithEndo.idEndo K`,
   `ModuleWithEndo.diagZeroOneFinTwo K`, and `ModuleWithEndo.unipotentJordanBlock K 2`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.GradedModuleWithEndo.IsTate`: Tate $\mathbb{Z}$-graded objects with parameter
  $q \in K^\times$.
- `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum`: pure weight-zero Tate spectrum in even
  degrees.
- `PaperLib.GradedModuleWithEndo.IsGoodGraded`: bounded, pure weight-zero Tate, degreewise
  semisimple $\mathbb{Z}$-graded objects.

## Main results

- `PaperLib.GradedModuleWithEndo.isSemisimpleGraded_kroneckerTensorObj_iff`,
  `PaperLib.GradedModuleWithEndo.isSemisimpleGraded_kroneckerTensorObj_iff_of_isAlgClosed`: sharp
  graded Kronecker tensor semisimplicity theorem over arbitrary and algebraically closed fields.
- `PaperLib.GradedModuleWithEndo.IsTate.isSemisimpleGraded`,
  `PaperLib.GradedModuleWithEndo.IsTate.kroneckerTensorObj`: automatic degreewise semisimplicity
  and monoidal closure of Tate objects.
- `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum.bijective_piece`,
  `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum.shift_two_mul_twist`,
  `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum.kroneckerTensorObj`: degreewise bijectivity,
  twisted even-shift invariance, and monoidal closure of pure weight-zero Tate spectra.
- `PaperLib.GradedModuleWithEndo.IsGoodGraded.isTate`,
  `PaperLib.GradedModuleWithEndo.isGoodGraded_iff_scalar`,
  `PaperLib.GradedModuleWithEndo.IsGoodGraded.kroneckerTensorObj`,
  `PaperLib.GradedModuleWithEndo.isGoodGraded_kroneckerTensorObj_iff`: Tate inclusion,
  scalar-action characterization, monoidal closure, and sharp graded Kronecker converse for good
  graded objects.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §3 & §10, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. XIV, §2 & Ch. XVII,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [A. A. Beilinson, J. Bernstein, P. Deligne, and O. Gabber, *Analyse et topologie sur les espaces
  singuliers. I : Faisceaux pervers*][bbd-1982] (2018), Astérisque 100, §5.1–5.4, MR751965.

## Tags

graded module with endomorphism, Tate object, pure weight zero, good graded,
Kronecker tensor product
-/

public section

namespace PaperLib

section FieldTate

universe u

namespace GradedModuleWithEndo

variable {K : Type u} [Field K]

/-! ### Graded Kronecker semisimplicity converse -/

private lemma isSemisimple_kronecker_summand {X Y : GradedModuleWithEndo.{u} K}
    (hss : (X.kroneckerTensorObj Y).IsSemisimpleGraded) (i j : ℤ) :
    ModuleWithEndo.IsSemisimple ((X.piece i).kroneckerTensorObj (Y.piece j)).endo := by
  let p₀ : DegSplitIdx.{u} (i + j) := ⟨⟨i⟩, ⟨j⟩, rfl⟩
  let F : DegSplitIdx.{u} (i + j) → ModuleWithEndo.{u} K := fun p ↦
    (X.piece p.left.down).kroneckerTensorObj (Y.piece p.right.down)
  have hss_ij : ModuleWithEndo.IsSemisimple (ModuleWithEndo.directSumObj F).endo := by
    have hpiece := isSemisimpleGraded_iff.mp hss (i + j)
    rwa [kroneckerTensorObj_piece] at hpiece
  exact ModuleWithEndo.isSemisimple_of_surjective_hom
    (ModuleWithEndo.directSumComponentHom F p₀)
    (ModuleWithEndo.directSumComponentHom_surjective F p₀) hss_ij

private lemma hasEigenvalue_prodObj_or {U V : ModuleWithEndo.{u} K} {μ : K}
    (hμ : ModuleWithEndo.HasEigenvalue (U.prodObj V).endo μ) :
    ModuleWithEndo.HasEigenvalue U.endo μ ∨ ModuleWithEndo.HasEigenvalue V.endo μ := by
  rcases (ModuleWithEndo.hasEigenvalue_iff _ _).mp hμ with ⟨⟨vx, vy⟩, hv_ne, hfv⟩
  rw [ModuleWithEndo.prodObj_endo_apply] at hfv
  by_cases hvx : vx = 0
  · exact Or.inr ((ModuleWithEndo.hasEigenvalue_iff _ _).mpr
      ⟨vy, fun hy ↦ hv_ne (Prod.ext hvx hy), congr_arg Prod.snd hfv⟩)
  · exact Or.inl ((ModuleWithEndo.hasEigenvalue_iff _ _).mpr
      ⟨vx, hvx, congr_arg Prod.fst hfv⟩)

private lemma exists_hasEigenvalue_piObj {ι : Type u} {F : ι → ModuleWithEndo.{u} K} {μ : K}
    (hμ : ModuleWithEndo.HasEigenvalue (ModuleWithEndo.piObj F).endo μ) :
    ∃ a : ι, ModuleWithEndo.HasEigenvalue (F a).endo μ := by
  rcases (ModuleWithEndo.hasEigenvalue_iff _ _).mp hμ with ⟨v, hv_ne, hfv⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv_ne
  have hfva : (F a).endo (v a) = μ • v a := by
    simpa [ModuleWithEndo.piObj_endo_apply] using congr_fun hfv a
  exact ⟨a, (ModuleWithEndo.hasEigenvalue_iff _ _).mpr ⟨v a, ha, hfva⟩⟩

/-- **Graded Kronecker Semisimplicity Theorem**: for $\mathbb{Z}$-graded objects $X, Y$ over any
field $K$ with nontrivial total spaces, degreewise split spectrum, and degreewise bijective
endomorphisms, $X \otimes^{\mathrm{Kr}}_K Y$ is degreewise semisimple (`IsSemisimpleGraded`) if and
only if both $X$ and $Y$ are degreewise semisimple. -/
theorem isSemisimpleGraded_kroneckerTensorObj_iff
    (X Y : GradedModuleWithEndo.{u} K)
    [hntX : Nontrivial X.totalObj.M] [hntY : Nontrivial Y.totalObj.M]
    (hsplitX : ∀ i : ℤ, ModuleWithEndo.HasSplitSpectrum (X.piece i))
    (hsplitY : ∀ j : ℤ, ModuleWithEndo.HasSplitSpectrum (Y.piece j))
    (hbijX : ∀ i : ℤ, Function.Bijective (X.piece i).endo)
    (hbijY : ∀ j : ℤ, Function.Bijective (Y.piece j).endo) :
    (X.kroneckerTensorObj Y).IsSemisimpleGraded ↔
      X.IsSemisimpleGraded ∧ Y.IsSemisimpleGraded := by
  refine ⟨fun hss ↦ ⟨isSemisimpleGraded_iff.mpr fun i ↦ ?_, isSemisimpleGraded_iff.mpr fun j ↦ ?_⟩,
    fun ⟨hX, hY⟩ ↦ hX.kroneckerTensorObj hY⟩
  · obtain ⟨j₀, hj₀⟩ := Y.nontrivial_totalObj_iff.mp hntY
    by_cases hXi : Nontrivial (X.piece i).M
    · exact ModuleWithEndo.isSemisimple_left_of_isSemisimple_kroneckerTensorObj
        (hsplitX i) (hsplitY j₀) (hbijX i) (hbijY j₀) (isSemisimple_kronecker_summand hss i j₀)
    · have : Subsingleton (X.piece i).M := not_nontrivial_iff_subsingleton.mp hXi
      exact ModuleWithEndo.isSemisimple_of_subsingleton _
  · obtain ⟨i₀, hi₀⟩ := X.nontrivial_totalObj_iff.mp hntX
    by_cases hYj : Nontrivial (Y.piece j).M
    · exact ModuleWithEndo.isSemisimple_right_of_isSemisimple_kroneckerTensorObj
        (hsplitX i₀) (hsplitY j) (hbijX i₀) (hbijY j) (isSemisimple_kronecker_summand hss i₀ j)
    · have : Subsingleton (Y.piece j).M := not_nontrivial_iff_subsingleton.mp hYj
      exact ModuleWithEndo.isSemisimple_of_subsingleton _

/-- **Graded Kronecker Semisimplicity Theorem over algebraically closed fields**: for degreewise
finite-dimensional $\mathbb{Z}$-graded objects $X, Y$ with nontrivial total spaces and degreewise
bijective endomorphisms over an algebraically closed field $K$, $X \otimes^{\mathrm{Kr}}_K Y$ is
degreewise semisimple (`IsSemisimpleGraded`) if and only if both $X$ and $Y$ are degreewise
semisimple. -/
theorem isSemisimpleGraded_kroneckerTensorObj_iff_of_isAlgClosed
    (X Y : GradedModuleWithEndo.{u} K) [IsAlgClosed K]
    [∀ i : ℤ, Module.Finite K (X.piece i).M] [∀ j : ℤ, Module.Finite K (Y.piece j).M]
    [Nontrivial X.totalObj.M] [Nontrivial Y.totalObj.M]
    (hbijX : ∀ i : ℤ, Function.Bijective (X.piece i).endo)
    (hbijY : ∀ j : ℤ, Function.Bijective (Y.piece j).endo) :
    (X.kroneckerTensorObj Y).IsSemisimpleGraded ↔
      X.IsSemisimpleGraded ∧ Y.IsSemisimpleGraded :=
  isSemisimpleGraded_kroneckerTensorObj_iff X Y
    (fun i ↦ ModuleWithEndo.hasSplitSpectrum_of_isAlgClosed (X.piece i))
    (fun j ↦ ModuleWithEndo.hasSplitSpectrum_of_isAlgClosed (Y.piece j)) hbijX hbijY

/-! ### Tate graded objects -/

/-- A $\mathbb{Z}$-graded object over $K$ is *Tate* (`PaperLib.GradedModuleWithEndo.IsTate`) with
parameter $q \in K^\times$ if each degree component is finite-dimensional and semisimple and every
eigenvalue in every degree is an integer power $q^k$ ($k \in \mathbb{Z}$). -/
def IsTate (X : GradedModuleWithEndo.{u} K) (q : Kˣ) : Prop :=
  ∀ i : ℤ, Module.Finite K (X.piece i).M ∧ ModuleWithEndo.IsSemisimple (X.piece i).endo ∧
    ∀ μ : K, ModuleWithEndo.HasEigenvalue (X.piece i).endo μ → ∃ k : ℤ, μ = (q : K) ^ k

/-- Equational unfolding of `PaperLib.GradedModuleWithEndo.IsTate`. -/
lemma isTate_def (X : GradedModuleWithEndo.{u} K) (q : Kˣ) :
    IsTate X q = (∀ i : ℤ, Module.Finite K (X.piece i).M ∧
      ModuleWithEndo.IsSemisimple (X.piece i).endo ∧
      ∀ μ : K, ModuleWithEndo.HasEigenvalue (X.piece i).endo μ → ∃ k : ℤ, μ = (q : K) ^ k) := by
  rfl

/-- Unfolding characterization of `PaperLib.GradedModuleWithEndo.IsTate`. -/
@[grind =]
lemma isTate_iff {X : GradedModuleWithEndo.{u} K} {q : Kˣ} :
    IsTate X q ↔ ∀ i : ℤ, Module.Finite K (X.piece i).M ∧
      ModuleWithEndo.IsSemisimple (X.piece i).endo ∧
      ∀ μ : K, ModuleWithEndo.HasEigenvalue (X.piece i).endo μ → ∃ k : ℤ, μ = (q : K) ^ k :=
  Iff.rfl

/-- Every degree component of a Tate graded object is finite-dimensional over $K$. -/
lemma IsTate.finite_piece {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (hX : IsTate X q) (i : ℤ) :
    Module.Finite K (X.piece i).M :=
  (hX i).1

/-- Every Tate graded object is degreewise semisimple (`IsSemisimpleGraded`). -/
lemma IsTate.isSemisimpleGraded {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (hX : IsTate X q) :
    X.IsSemisimpleGraded :=
  isSemisimpleGraded_iff.mpr fun i ↦ (hX i).2.1

/-- Every eigenvalue in degree $i$ of a Tate graded object with parameter $q$ is an integer power
$q^k$. -/
lemma IsTate.exists_zpow_of_hasEigenvalue {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (hX : IsTate X q) {i : ℤ} {μ : K}
    (hμ : ModuleWithEndo.HasEigenvalue (X.piece i).endo μ) :
    ∃ k : ℤ, μ = (q : K) ^ k :=
  (hX i).2.2 μ hμ

/-- Cohomological degree shifts preserve `PaperLib.GradedModuleWithEndo.IsTate`. -/
lemma IsTate.shift {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (hX : IsTate X q) (m : ℤ) :
    IsTate (X.shift m) q :=
  fun i ↦ hX (i + m)

/-- Binary graded direct sums preserve `PaperLib.GradedModuleWithEndo.IsTate`. -/
lemma IsTate.prodObj {q : Kˣ} {X Y : GradedModuleWithEndo.{u} K}
    (hX : IsTate X q) (hY : IsTate Y q) :
    IsTate (X.prodObj Y) q := fun i ↦ by
  have := hX.finite_piece i
  have := hY.finite_piece i
  rw [prodObj_piece]
  refine ⟨(inferInstance : Module.Finite K ((X.piece i).M × (Y.piece i).M)),
    ModuleWithEndo.isSemisimple_prodObj (hX i).2.1 (hY i).2.1, fun μ hμ ↦ ?_⟩
  rcases hasEigenvalue_prodObj_or hμ with hμX | hμY
  · exact hX.exists_zpow_of_hasEigenvalue hμX
  · exact hY.exists_zpow_of_hasEigenvalue hμY

/-- Finite indexed graded direct sums preserve `PaperLib.GradedModuleWithEndo.IsTate`. -/
lemma IsTate.piObj {ι : Type u} [Finite ι] {q : Kˣ} {X : ι → GradedModuleWithEndo.{u} K}
    (hX : ∀ a : ι, IsTate (X a) q) :
    IsTate (piObj X) q := fun i ↦ by
  have : ∀ a : ι, Module.Finite K ((X a).piece i).M := fun a ↦ (hX a).finite_piece i
  rw [piObj_piece]
  refine ⟨(inferInstance : Module.Finite K (∀ a : ι, ((X a).piece i).M)),
    ModuleWithEndo.isSemisimple_piObj _ fun a ↦ (hX a i).2.1, fun μ hμ ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_hasEigenvalue_piObj hμ
  exact (hX a).exists_zpow_of_hasEigenvalue ha

/-- For bounded-support graded objects, `PaperLib.GradedModuleWithEndo.IsTate` is preserved under
graded Kronecker tensor products. -/
theorem IsTate.kroneckerTensorObj {q : Kˣ} {X Y : GradedModuleWithEndo.{u} K}
    (hX_bdd : X.HasBoundedSupport) (hY_bdd : Y.HasBoundedSupport)
    (hX : IsTate X q) (hY : IsTate Y q) :
    IsTate (X.kroneckerTensorObj Y) q := fun k ↦ by
  let F : DegSplitIdx.{u} k → ModuleWithEndo.{u} K := fun p ↦
    (X.piece p.left.down).kroneckerTensorObj (Y.piece p.right.down)
  have : ∀ p : DegSplitIdx.{u} k, Module.Finite K (F p).M := fun p ↦ by
    have := hX.finite_piece p.left.down
    have := hY.finite_piece p.right.down
    exact ModuleWithEndo.kroneckerTensorObj_finite _ _
  have hss_k := isSemisimpleGraded_iff.mp
    (hX.isSemisimpleGraded.kroneckerTensorObj hY.isSemisimpleGraded) k
  rw [kroneckerTensorObj_piece] at hss_k ⊢
  refine ⟨ModuleWithEndo.directSumObj_finite_of_bddSupport F (hX_bdd.kronecker_summands hY_bdd k),
    hss_k, fun μ hμ ↦ ?_⟩
  obtain ⟨p, hp⟩ := (ModuleWithEndo.hasEigenvalue_directSumObj_iff F μ).mp hμ
  have := hX.finite_piece p.left.down
  have := hY.finite_piece p.right.down
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, rfl⟩ :=
    ModuleWithEndo.exists_mul_hasEigenvalue_of_hasEigenvalue_kroneckerTensorObj
      (hX p.left.down).2.1.hasSplitSpectrum (hY p.right.down).2.1.hasSplitSpectrum hp
  obtain ⟨k₁, rfl⟩ := hX.exists_zpow_of_hasEigenvalue hμ₁
  obtain ⟨k₂, rfl⟩ := hY.exists_zpow_of_hasEigenvalue hμ₂
  exact ⟨k₁ + k₂, (zpow_add₀ q.ne_zero k₁ k₂).symm⟩

/-! ### Pure weight-zero Tate spectrum -/

/-- A $\mathbb{Z}$-graded object over $K$ has *pure weight-zero Tate spectrum*
(`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum`) with parameter $q \in K^\times$ if it is
even-graded, has split spectrum in every degree, and every eigenvalue in degree $2r$ equals
$q^r$. -/
def HasPureTateSpectrum (X : GradedModuleWithEndo.{u} K) (q : Kˣ) : Prop :=
  X.IsEvenGraded ∧ (∀ i : ℤ, ModuleWithEndo.HasSplitSpectrum (X.piece i)) ∧
    ∀ (r : ℤ) (μ : K), ModuleWithEndo.HasEigenvalue (X.piece (2 * r)).endo μ → μ = (q : K) ^ r

/-- Equational unfolding of `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum`. -/
lemma hasPureTateSpectrum_def (X : GradedModuleWithEndo.{u} K) (q : Kˣ) :
    HasPureTateSpectrum X q =
      (X.IsEvenGraded ∧ (∀ i : ℤ, ModuleWithEndo.HasSplitSpectrum (X.piece i)) ∧
        ∀ (r : ℤ) (μ : K), ModuleWithEndo.HasEigenvalue (X.piece (2 * r)).endo μ →
          μ = (q : K) ^ r) := by
  rfl

/-- Unfolding characterization of `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum`. -/
@[grind =]
lemma hasPureTateSpectrum_iff {X : GradedModuleWithEndo.{u} K} {q : Kˣ} :
    HasPureTateSpectrum X q ↔
      X.IsEvenGraded ∧ (∀ i : ℤ, ModuleWithEndo.HasSplitSpectrum (X.piece i)) ∧
      ∀ (r : ℤ) (μ : K), ModuleWithEndo.HasEigenvalue (X.piece (2 * r)).endo μ →
        μ = (q : K) ^ r :=
  Iff.rfl

/-- Projection from `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum` to `IsEvenGraded`. -/
lemma HasPureTateSpectrum.isEvenGraded {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (hX : HasPureTateSpectrum X q) :
    X.IsEvenGraded :=
  hX.1

/-- Every degree component of an object satisfying
`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum` has split spectrum. -/
lemma HasPureTateSpectrum.hasSplitSpectrum_piece {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (hX : HasPureTateSpectrum X q) (i : ℤ) :
    ModuleWithEndo.HasSplitSpectrum (X.piece i) :=
  hX.2.1 i

/-- Every eigenvalue in degree $2r$ of an object satisfying
`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum` equals $q^r$. -/
lemma HasPureTateSpectrum.eq_zpow_of_hasEigenvalue {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (hX : HasPureTateSpectrum X q) {r : ℤ} {μ : K}
    (hμ : ModuleWithEndo.HasEigenvalue (X.piece (2 * r)).endo μ) :
    μ = (q : K) ^ r :=
  hX.2.2 r μ hμ

private lemma hasEigenvalue_piece_congr (X : GradedModuleWithEndo.{u} K)
    {i j : ℤ} (h : i = j) (μ : K) :
    ModuleWithEndo.HasEigenvalue (X.piece i).endo μ ↔
      ModuleWithEndo.HasEigenvalue (X.piece j).endo μ := by
  subst h; rfl

/-- Every object satisfying `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum` has bijective
endomorphisms in all degrees. -/
lemma HasPureTateSpectrum.bijective_piece {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (hX : HasPureTateSpectrum X q) (i : ℤ) :
    Function.Bijective (X.piece i).endo := by
  have : Module.Finite K (X.piece i).M := (hX.hasSplitSpectrum_piece i).finite
  have hinj : Function.Injective (X.piece i).endo :=
    (injective_iff_map_eq_zero (X.piece i).endo).mpr fun v hv ↦ by
      by_contra hv_ne
      have heig0 : ModuleWithEndo.HasEigenvalue (X.piece i).endo 0 :=
        (ModuleWithEndo.hasEigenvalue_iff _ _).mpr ⟨v, hv_ne, by rw [hv, zero_smul]⟩
      rcases Int.even_or_odd i with ⟨r, rfl⟩ | hoi
      · have heig0' := (hasEigenvalue_piece_congr X (by omega : r + r = 2 * r) 0).mp heig0
        exact zpow_ne_zero r q.ne_zero (hX.eq_zpow_of_hasEigenvalue heig0').symm
      · have := isEvenGraded_iff.mp hX.isEvenGraded i hoi
        exact hv_ne (Subsingleton.elim _ _)
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Binary graded direct sums preserve `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum`. -/
lemma HasPureTateSpectrum.prodObj {q : Kˣ} {X Y : GradedModuleWithEndo.{u} K}
    (hX : HasPureTateSpectrum X q) (hY : HasPureTateSpectrum Y q) :
    HasPureTateSpectrum (X.prodObj Y) q := by
  refine ⟨hX.isEvenGraded.prodObj hY.isEvenGraded,
    fun i ↦ by
      rw [prodObj_piece]
      exact ModuleWithEndo.hasSplitSpectrum_prodObj
        (hX.hasSplitSpectrum_piece i) (hY.hasSplitSpectrum_piece i),
    fun r μ hμ ↦ ?_⟩
  rw [prodObj_piece] at hμ
  rcases hasEigenvalue_prodObj_or hμ with hμX | hμY
  · exact hX.eq_zpow_of_hasEigenvalue hμX
  · exact hY.eq_zpow_of_hasEigenvalue hμY

/-- Finite indexed graded direct sums preserve
`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum`. -/
lemma HasPureTateSpectrum.piObj {ι : Type u} [Finite ι] {q : Kˣ}
    {X : ι → GradedModuleWithEndo.{u} K} (hX : ∀ a : ι, HasPureTateSpectrum (X a) q) :
    HasPureTateSpectrum (piObj X) q := by
  refine ⟨IsEvenGraded.piObj fun a ↦ (hX a).isEvenGraded,
    fun i ↦ by
      rw [piObj_piece]
      exact ModuleWithEndo.hasSplitSpectrum_piObj _ fun a ↦ (hX a).hasSplitSpectrum_piece i,
    fun r μ hμ ↦ ?_⟩
  rw [piObj_piece] at hμ
  obtain ⟨a, ha⟩ := exists_hasEigenvalue_piObj hμ
  exact (hX a).eq_zpow_of_hasEigenvalue ha

/-- Even degree shifts paired with inverse Tate twists $q^{-m}$ preserve
`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum`. -/
lemma HasPureTateSpectrum.shift_two_mul_twist {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (hX : HasPureTateSpectrum X q) (m : ℤ) :
    HasPureTateSpectrum ((X.shift (2 * m)).twist ((q : K) ^ (-m))) q := by
  refine ⟨(hX.isEvenGraded.shift_two_mul m).twist _, fun i ↦ ?_, fun r μ hμ ↦ ?_⟩
  · rw [twist_piece, shift_piece]
    exact ModuleWithEndo.hasSplitSpectrum_smul_endo (hX.hasSplitSpectrum_piece (i + 2 * m)) _
  · rw [twist_piece, shift_piece, ModuleWithEndo.hasEigenvalue_iff] at hμ
    rcases hμ with ⟨v, hv, hfv⟩
    have hfv1 : (X.piece (2 * r + 2 * m)).endo v = ((q : K) ^ m * μ) • v := by
      have h2 := congr_arg ((q : K) ^ m • ·) hfv
      have hzpow : (q : K) ^ m * (q : K) ^ (-m) = 1 := by
        rw [← zpow_add₀ q.ne_zero, add_neg_cancel, zpow_zero]
      rwa [LinearMap.smul_apply, smul_smul, hzpow, one_smul, smul_smul] at h2
    have heig' : ModuleWithEndo.HasEigenvalue (X.piece (2 * (r + m))).endo ((q : K) ^ m * μ) :=
      (hasEigenvalue_piece_congr X (by omega) _).mp
        ((ModuleWithEndo.hasEigenvalue_iff _ _).mpr ⟨v, hv, hfv1⟩)
    have heq := hX.eq_zpow_of_hasEigenvalue heig'
    calc μ = (q : K) ^ (-m) * ((q : K) ^ m * μ) := by
          rw [← mul_assoc, ← zpow_add₀ q.ne_zero, neg_add_cancel, zpow_zero, one_mul]
      _ = (q : K) ^ (-m) * (q : K) ^ (r + m) := by rw [heq]
      _ = (q : K) ^ r := by rw [← zpow_add₀ q.ne_zero]; congr 1; omega

/-- For bounded-support graded objects, `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum` is
preserved under graded Kronecker tensor products. -/
theorem HasPureTateSpectrum.kroneckerTensorObj {q : Kˣ} {X Y : GradedModuleWithEndo.{u} K}
    (hX_bdd : X.HasBoundedSupport) (hY_bdd : Y.HasBoundedSupport)
    (hX : HasPureTateSpectrum X q) (hY : HasPureTateSpectrum Y q) :
    HasPureTateSpectrum (X.kroneckerTensorObj Y) q := by
  refine ⟨hX.isEvenGraded.kroneckerTensorObj hY.isEvenGraded, fun k ↦ ?_, fun r μ hμ ↦ ?_⟩
  · let F : DegSplitIdx.{u} k → ModuleWithEndo.{u} K := fun p ↦
      (X.piece p.left.down).kroneckerTensorObj (Y.piece p.right.down)
    rw [kroneckerTensorObj_piece]
    exact ModuleWithEndo.hasSplitSpectrum_directSumObj_of_bddSupport F
      (hX_bdd.kronecker_summands hY_bdd k) fun p ↦
        ModuleWithEndo.hasSplitSpectrum_kroneckerTensorObj
          (hX.hasSplitSpectrum_piece p.left.down) (hY.hasSplitSpectrum_piece p.right.down)
  · rw [kroneckerTensorObj_piece] at hμ
    obtain ⟨⟨⟨i⟩, ⟨j⟩, hij⟩, hμ_ij⟩ := (ModuleWithEndo.hasEigenvalue_directSumObj_iff _ μ).mp hμ
    rcases Int.even_or_odd i with ⟨a, rfl⟩ | hoi
    · have ha : a + a = 2 * a := by omega
      have hj : j = 2 * (r - a) := by dsimp only at hij; omega
      obtain ⟨μ₁, μ₂, hμ₁, hμ₂, rfl⟩ :=
        ModuleWithEndo.exists_mul_hasEigenvalue_of_hasEigenvalue_kroneckerTensorObj
          (hX.hasSplitSpectrum_piece (a + a)) (hY.hasSplitSpectrum_piece j) hμ_ij
      have hμ₁' := (hasEigenvalue_piece_congr X ha μ₁).mp hμ₁
      have hμ₂' := (hasEigenvalue_piece_congr Y hj μ₂).mp hμ₂
      rw [hX.eq_zpow_of_hasEigenvalue hμ₁', hY.eq_zpow_of_hasEigenvalue hμ₂',
        ← zpow_add₀ q.ne_zero, add_sub_cancel]
    · rcases (ModuleWithEndo.hasEigenvalue_iff _ _).mp hμ_ij with ⟨v, hv_ne, _⟩
      have := isEvenGraded_iff.mp hX.isEvenGraded i hoi
      exact False.elim (hv_ne (Subsingleton.elim _ _))

/-! ### Good graded objects -/

/-- A $\mathbb{Z}$-graded object over $K$ is *good* (`PaperLib.GradedModuleWithEndo.IsGoodGraded`)
with parameter $q \in K^\times$ if it has bounded support, pure weight-zero Tate spectrum
(`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum`), and degreewise semisimple endomorphisms
(`IsSemisimpleGraded`). -/
def IsGoodGraded (X : GradedModuleWithEndo.{u} K) (q : Kˣ) : Prop :=
  X.HasBoundedSupport ∧ HasPureTateSpectrum X q ∧ X.IsSemisimpleGraded

/-- Equational unfolding of `PaperLib.GradedModuleWithEndo.IsGoodGraded`. -/
lemma isGoodGraded_def (X : GradedModuleWithEndo.{u} K) (q : Kˣ) :
    IsGoodGraded X q = (X.HasBoundedSupport ∧ HasPureTateSpectrum X q ∧ X.IsSemisimpleGraded) := by
  rfl

/-- Unfolding characterization of `PaperLib.GradedModuleWithEndo.IsGoodGraded`. -/
@[grind =]
lemma isGoodGraded_iff {X : GradedModuleWithEndo.{u} K} {q : Kˣ} :
    IsGoodGraded X q ↔ X.HasBoundedSupport ∧ HasPureTateSpectrum X q ∧ X.IsSemisimpleGraded :=
  Iff.rfl

/-- Projection from `PaperLib.GradedModuleWithEndo.IsGoodGraded` to `HasBoundedSupport`. -/
lemma IsGoodGraded.hasBoundedSupport {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (h : IsGoodGraded X q) :
    X.HasBoundedSupport :=
  h.1

/-- Projection from `PaperLib.GradedModuleWithEndo.IsGoodGraded` to
`PaperLib.GradedModuleWithEndo.HasPureTateSpectrum`. -/
lemma IsGoodGraded.hasPureTateSpectrum {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (h : IsGoodGraded X q) :
    HasPureTateSpectrum X q :=
  h.2.1

/-- Projection from `PaperLib.GradedModuleWithEndo.IsGoodGraded` to `IsSemisimpleGraded`. -/
lemma IsGoodGraded.isSemisimpleGraded {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (h : IsGoodGraded X q) :
    X.IsSemisimpleGraded :=
  h.2.2

/-- Every `PaperLib.GradedModuleWithEndo.IsGoodGraded` object is even-graded. -/
lemma IsGoodGraded.isEvenGraded {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (h : IsGoodGraded X q) :
    X.IsEvenGraded :=
  h.hasPureTateSpectrum.isEvenGraded

/-- Every `PaperLib.GradedModuleWithEndo.IsGoodGraded` object satisfies
`PaperLib.GradedModuleWithEndo.IsTate`. -/
lemma IsGoodGraded.isTate {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (h : IsGoodGraded X q) :
    IsTate X q := fun i ↦ by
  refine ⟨(h.hasPureTateSpectrum.hasSplitSpectrum_piece i).finite,
    isSemisimpleGraded_iff.mp h.isSemisimpleGraded i, fun μ hμ ↦ ?_⟩
  rcases Int.even_or_odd i with ⟨r, rfl⟩ | hoi
  · have hr : r + r = 2 * r := by omega
    exact ⟨r, h.hasPureTateSpectrum.eq_zpow_of_hasEigenvalue
      ((hasEigenvalue_piece_congr X hr μ).mp hμ)⟩
  · rcases (ModuleWithEndo.hasEigenvalue_iff _ _).mp hμ with ⟨v, hv_ne, _⟩
    have := isEvenGraded_iff.mp h.isEvenGraded i hoi
    exact False.elim (hv_ne (Subsingleton.elim _ _))

/-- Scalar-action characterization of `PaperLib.GradedModuleWithEndo.IsGoodGraded`: $X$ satisfies
`IsGoodGraded X q` if and only if $X$ has bounded support, is even-graded, is degreewise
finite-dimensional, and `(X.piece (2 * r)).endo` acts as scalar multiplication by $q^r$ for every
$r \in \mathbb{Z}$. -/
theorem isGoodGraded_iff_scalar (X : GradedModuleWithEndo.{u} K) (q : Kˣ) :
    IsGoodGraded X q ↔
      X.HasBoundedSupport ∧ X.IsEvenGraded ∧ (∀ i : ℤ, Module.Finite K (X.piece i).M) ∧
        ∀ r : ℤ, (X.piece (2 * r)).endo = (q : K) ^ r • LinearMap.id := by
  refine ⟨fun h ↦
      ⟨h.hasBoundedSupport, h.isEvenGraded,
        fun i ↦ (h.hasPureTateSpectrum.hasSplitSpectrum_piece i).finite, fun r ↦ ?_⟩,
    fun ⟨hbdd, heven, hfin, hscalar⟩ ↦ ?_⟩
  · rcases (ModuleWithEndo.isSemisimple_iff _).mp
        (isSemisimpleGraded_iff.mp h.isSemisimpleGraded (2 * r)) with ⟨ι, b, μ, hb⟩
    refine b.ext fun j ↦ ?_
    have hμj : μ j = (q : K) ^ r := h.hasPureTateSpectrum.eq_zpow_of_hasEigenvalue
      ((ModuleWithEndo.hasEigenvalue_iff _ _).mpr ⟨b j, b.ne_zero j, hb j⟩)
    rw [hb j, hμj, LinearMap.smul_apply, LinearMap.id_apply]
  · have hss : X.IsSemisimpleGraded := isSemisimpleGraded_iff.mpr fun i ↦ by
      rcases Int.even_or_odd i with ⟨r, rfl⟩ | ho
      · have hr : r + r = 2 * r := by omega
        rw [hr, hscalar r]
        exact ModuleWithEndo.isSemisimple_smul_id_of_free _
      · have := isEvenGraded_iff.mp heven i ho
        exact ModuleWithEndo.isSemisimple_of_subsingleton _
    refine ⟨hbdd, ⟨heven, fun i ↦ by
      have := hfin i
      exact (isSemisimpleGraded_iff.mp hss i).hasSplitSpectrum,
      fun r μ hμ ↦ ?_⟩, hss⟩
    rcases (ModuleWithEndo.hasEigenvalue_iff _ _).mp hμ with ⟨v, hv, hfv⟩
    rw [hscalar r, LinearMap.smul_apply, LinearMap.id_apply] at hfv
    have hsub : ((q : K) ^ r - μ) • v = 0 := by rw [sub_smul, hfv, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)).symm

/-- Binary graded direct sums preserve `PaperLib.GradedModuleWithEndo.IsGoodGraded`. -/
lemma IsGoodGraded.prodObj {q : Kˣ} {X Y : GradedModuleWithEndo.{u} K}
    (hX : IsGoodGraded X q) (hY : IsGoodGraded Y q) :
    IsGoodGraded (X.prodObj Y) q :=
  ⟨hX.hasBoundedSupport.prodObj hY.hasBoundedSupport,
   hX.hasPureTateSpectrum.prodObj hY.hasPureTateSpectrum,
   hX.isSemisimpleGraded.prodObj hY.isSemisimpleGraded⟩

/-- Finite indexed graded direct sums preserve `PaperLib.GradedModuleWithEndo.IsGoodGraded`. -/
lemma IsGoodGraded.piObj {ι : Type u} [Finite ι] {q : Kˣ}
    {X : ι → GradedModuleWithEndo.{u} K} (hX : ∀ a : ι, IsGoodGraded (X a) q) :
    IsGoodGraded (piObj X) q :=
  ⟨HasBoundedSupport.piObj fun a ↦ (hX a).hasBoundedSupport,
   HasPureTateSpectrum.piObj fun a ↦ (hX a).hasPureTateSpectrum,
   IsSemisimpleGraded.piObj fun a ↦ (hX a).isSemisimpleGraded⟩

/-- Even degree shifts paired with inverse Tate twists $q^{-m}$ preserve
`PaperLib.GradedModuleWithEndo.IsGoodGraded`. -/
lemma IsGoodGraded.shift_two_mul_twist {q : Kˣ} {X : GradedModuleWithEndo.{u} K}
    (hX : IsGoodGraded X q) (m : ℤ) :
    IsGoodGraded ((X.shift (2 * m)).twist ((q : K) ^ (-m))) q :=
  ⟨(hX.hasBoundedSupport.shift (2 * m)).twist _,
   hX.hasPureTateSpectrum.shift_two_mul_twist m,
   (hX.isSemisimpleGraded.shift (2 * m)).twist _⟩

/-- Graded Kronecker tensor products preserve `PaperLib.GradedModuleWithEndo.IsGoodGraded`. -/
theorem IsGoodGraded.kroneckerTensorObj {q : Kˣ} {X Y : GradedModuleWithEndo.{u} K}
    (hX : IsGoodGraded X q) (hY : IsGoodGraded Y q) :
    IsGoodGraded (X.kroneckerTensorObj Y) q :=
  ⟨hX.hasBoundedSupport.kroneckerTensorObj hY.hasBoundedSupport,
   hX.hasPureTateSpectrum.kroneckerTensorObj hX.hasBoundedSupport hY.hasBoundedSupport
     hY.hasPureTateSpectrum,
   hX.isSemisimpleGraded.kroneckerTensorObj hY.isSemisimpleGraded⟩

/-- **Good Graded Kronecker Converse**: for bounded-support graded objects $X, Y$ with nontrivial
total spaces and pure weight-zero Tate spectrum (`HasPureTateSpectrum`),
$X \otimes^{\mathrm{Kr}}_K Y$ satisfies `IsGoodGraded` if and only if both $X$ and $Y$ satisfy
`IsGoodGraded`. -/
theorem isGoodGraded_kroneckerTensorObj_iff {q : Kˣ}
    (X Y : GradedModuleWithEndo.{u} K)
    [Nontrivial X.totalObj.M] [Nontrivial Y.totalObj.M]
    (hX_bdd : X.HasBoundedSupport) (hY_bdd : Y.HasBoundedSupport)
    (hX_tate : HasPureTateSpectrum X q) (hY_tate : HasPureTateSpectrum Y q) :
    IsGoodGraded (X.kroneckerTensorObj Y) q ↔ IsGoodGraded X q ∧ IsGoodGraded Y q := by
  refine ⟨fun hgood ↦ ?_, fun ⟨hX, hY⟩ ↦ hX.kroneckerTensorObj hY⟩
  have hss := (isSemisimpleGraded_kroneckerTensorObj_iff X Y
    hX_tate.hasSplitSpectrum_piece hY_tate.hasSplitSpectrum_piece
    hX_tate.bijective_piece hY_tate.bijective_piece).mp hgood.isSemisimpleGraded
  exact ⟨⟨hX_bdd, hX_tate, hss.1⟩, ⟨hY_bdd, hY_tate, hss.2⟩⟩

/-! ### Non-vacuity and separation examples -/

private lemma hasEigenvalue_single_self {d k : ℤ} (h : k = d) (V : ModuleWithEndo.{u} K) (μ : K) :
    ModuleWithEndo.HasEigenvalue ((single d V).piece k).endo μ ↔
      ModuleWithEndo.HasEigenvalue V.endo μ := by
  rw [h, single_piece_self]

/-- Non-vacuity witness for `PaperLib.GradedModuleWithEndo.IsGoodGraded`: concentrating `idEndo K`
in degree $0$ yields a nontrivial good graded object. -/
@[simp]
lemma isGoodGraded_single_zero_idEndo (q : Kˣ) :
    IsGoodGraded (single 0 (ModuleWithEndo.idEndo K)) q := by
  refine (isGoodGraded_iff_scalar _ q).mpr
    ⟨hasBoundedSupport_single 0 _, isEvenGraded_single_zero _, fun i ↦ ?_, fun r ↦ ?_⟩
  · by_cases hi0 : i = 0
    · subst hi0
      rw [single_piece_self]
      exact (inferInstance : Module.Finite K K)
    · rw [single_piece_of_ne hi0]
      infer_instance
  · by_cases hr0 : r = 0
    · subst hr0
      have h20 : (2 : ℤ) * 0 = 0 := rfl
      rw [h20, single_piece_self, ModuleWithEndo.idEndo_endo, zpow_zero, one_smul]
    · rw [single_piece_of_ne (by omega)]
      exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- Non-vacuity witness for `PaperLib.GradedModuleWithEndo.IsTate`: concentrating `idEndo K` in
degree $0$ yields a nontrivial Tate graded object. -/
@[simp]
lemma isTate_single_zero_idEndo (q : Kˣ) :
    IsTate (single 0 (ModuleWithEndo.idEndo K)) q :=
  (isGoodGraded_single_zero_idEndo q).isTate

private lemma hasEigenvalue_diagZeroOneFinTwo_zero :
    ModuleWithEndo.HasEigenvalue (ModuleWithEndo.diagZeroOneFinTwo K).endo 0 := by
  let f0 : Fin 2 := 0
  refine (ModuleWithEndo.hasEigenvalue_iff _ _).mpr
    ⟨Pi.single f0 1, fun h ↦ one_ne_zero (Pi.single_eq_zero_iff.mp h), ?_⟩
  rw [ModuleWithEndo.diagZeroOneFinTwo_endo]
  ext j
  fin_cases j <;> simp [f0]

/-- Concentrating `diagZeroOneFinTwo K` in degree $0$ yields an even-graded degreewise semisimple
object with nontrivial total space. -/
lemma isSemisimpleGraded_single_zero_diagZeroOneFinTwo :
    (single 0 (ModuleWithEndo.diagZeroOneFinTwo K)).IsSemisimpleGraded :=
  (isSemisimpleGraded_single_iff 0 _).mpr (ModuleWithEndo.isSemisimple_diagZeroOneFinTwo K)

/-- Non-tautology witness for `PaperLib.GradedModuleWithEndo.IsTate` on an even-graded semisimple
nontrivial object: `single 0 (diagZeroOneFinTwo K)` does not satisfy `IsTate` because $0$ is an
eigenvalue. -/
lemma not_isTate_single_zero_diagZeroOneFinTwo (q : Kˣ) :
    ¬ IsTate (single 0 (ModuleWithEndo.diagZeroOneFinTwo K)) q := by
  intro htate
  have heig0 := (hasEigenvalue_single_self (d := 0) (k := 0) rfl _ (0 : K)).mpr
    hasEigenvalue_diagZeroOneFinTwo_zero
  obtain ⟨k, hk⟩ := htate.exists_zpow_of_hasEigenvalue heig0
  exact zpow_ne_zero k q.ne_zero hk.symm

/-- Non-tautology witness for `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum` on an even-graded
semisimple nontrivial object: `single 0 (diagZeroOneFinTwo K)` does not satisfy
`HasPureTateSpectrum`. -/
lemma not_hasPureTateSpectrum_single_zero_diagZeroOneFinTwo (q : Kˣ) :
    ¬ HasPureTateSpectrum (single 0 (ModuleWithEndo.diagZeroOneFinTwo K)) q := by
  intro hpure
  have heig0 := (hasEigenvalue_single_self (d := 0) (k := 2 * 0) rfl _ (0 : K)).mpr
    hasEigenvalue_diagZeroOneFinTwo_zero
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using (hpure.eq_zpow_of_hasEigenvalue heig0).symm)

/-- Non-vacuity witness for `PaperLib.GradedModuleWithEndo.HasPureTateSpectrum` on a non-semisimple
nontrivial object: `single 0 (unipotentJordanBlock K 2)` has pure weight-zero Tate spectrum. -/
lemma hasPureTateSpectrum_single_zero_unipotentJordanBlock_two (q : Kˣ) :
    HasPureTateSpectrum (single 0 (ModuleWithEndo.unipotentJordanBlock K 2)) q := by
  let f0 : Fin 2 := 0
  let f1 : Fin 2 := 1
  have hsplit : ∀ i : ℤ, ModuleWithEndo.HasSplitSpectrum
      ((single 0 (ModuleWithEndo.unipotentJordanBlock K 2)).piece i) := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0
      rw [single_piece_self]
      exact ModuleWithEndo.hasSplitSpectrum_unipotentJordanBlock 2
    · rw [single_piece_of_ne hi0]
      exact ModuleWithEndo.hasSplitSpectrum_of_subsingleton _
  refine ⟨isEvenGraded_single_zero _, hsplit, fun r μ hμ ↦ ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    rw [zpow_zero]
    rcases (ModuleWithEndo.hasEigenvalue_iff _ _).mp
        ((hasEigenvalue_single_self (d := 0) (k := 2 * 0) rfl _ μ).mp hμ) with ⟨v, hv_ne, hfv⟩
    by_cases hv1 : v f1 = 0
    · have hv0 : v f0 ≠ 0 := fun h0 ↦ hv_ne (funext fun j ↦ by
        fin_cases j
        · exact h0
        · exact hv1)
      have h0eq : v f0 + v f1 = μ * v f0 := by
        have h0 := congr_fun hfv f0
        rw [ModuleWithEndo.unipotentJordanBlock_endo_apply] at h0
        simpa [f0, f1] using h0
      rw [hv1, add_zero] at h0eq
      exact mul_right_cancel₀ hv0 (by rw [one_mul]; exact h0eq.symm)
    · have h1eq : v f1 = μ * v f1 := by
        have h1 := congr_fun hfv f1
        rw [ModuleWithEndo.unipotentJordanBlock_endo_apply] at h1
        simpa [f1] using h1
      exact mul_right_cancel₀ hv1 (by rw [one_mul]; exact h1eq.symm)
  · rw [single_piece_of_ne (by omega), ModuleWithEndo.hasEigenvalue_iff] at hμ
    rcases hμ with ⟨v, hv_ne, _⟩
    exact False.elim (hv_ne (Subsingleton.elim _ _))

/-- Non-tautology witness for `IsSemisimpleGraded`: `single 0 (unipotentJordanBlock K 2)` is not
degreewise semisimple. -/
lemma not_isSemisimpleGraded_single_zero_unipotentJordanBlock_two :
    ¬ (single 0 (ModuleWithEndo.unipotentJordanBlock K 2)).IsSemisimpleGraded :=
  fun hss ↦ ModuleWithEndo.not_isSemisimple_unipotentJordanBlock_of_two_le (le_refl 2)
    ((isSemisimpleGraded_single_iff 0 _).mp hss)

/-- Non-tautology witness for `PaperLib.GradedModuleWithEndo.IsGoodGraded` on a nontrivial object
satisfying `HasBoundedSupport` and `HasPureTateSpectrum`: `single 0 (unipotentJordanBlock K 2)`
does not satisfy `IsGoodGraded`. -/
lemma not_isGoodGraded_single_zero_unipotentJordanBlock_two (q : Kˣ) :
    ¬ IsGoodGraded (single 0 (ModuleWithEndo.unipotentJordanBlock K 2)) q :=
  fun hgood ↦ not_isSemisimpleGraded_single_zero_unipotentJordanBlock_two hgood.isSemisimpleGraded

end GradedModuleWithEndo

end FieldTate

end PaperLib
