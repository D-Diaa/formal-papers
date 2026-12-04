/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Kronecker
public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.SplitSpectrum

import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.Semisimplicity

/-!
# Graded Modules with Endomorphism, Bounded Support, Evenness, and Semisimplicity

This module formalizes $\mathbb{Z}$-graded modules equipped with degree-preserving linear
endomorphisms over a commutative ring and over fields, together with cohomological support bounds,
evenness, and degreewise semisimplicity:
1. The type `GradedModuleWithEndo R` of $\mathbb{Z}$-graded objects in `ModuleWithEndo R`, bounded
   cohomological support (`HasBoundedSupport`), the zero and constant graded objects (`zero`,
   `constObj`), single-degree concentrations (`single`), cohomological degree shifts (`shift`),
   scalar endomorphism twists (`twist`), the ungraded total direct sum (`totalObj`) with finite
   generation, bijectivity, and nontriviality characterizations, binary and indexed graded direct
   sums (`prodObj`, `piObj`), and the graded multiplicative Kronecker tensor product
   (`kroneckerTensorObj`).
2. Even-graded objects (`IsEvenGraded`), positive and negative nontrivial witnesses on
   single-degree concentrations (`isEvenGraded_single_zero`,
   `not_isEvenGraded_single_one_idEndo`), and preservation under binary and indexed graded direct
   sums, even shifts, scalar twists, and graded Kronecker tensor products.
3. Degreewise semisimple graded objects (`IsSemisimpleGraded`), characterization and nontrivial
   witnesses on single-degree concentrations (`isSemisimpleGraded_single_iff`,
   `isSemisimpleGraded_single_idEndo`, `not_isSemisimpleGraded_single_nilpotentTwoByTwo`),
   preservation under shifts, twists, and binary direct sums over commutative rings, equivalence
   with ungraded semisimplicity of `totalObj` over fields
   (`isSemisimpleGraded_iff_isSemisimple_totalObj`), and preservation under finite indexed graded
   direct sums and graded Kronecker tensor products over fields.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.GradedModuleWithEndo`: $\mathbb{Z}$-graded modules with degree-preserving endomorphism.
- `PaperLib.GradedModuleWithEndo.HasBoundedSupport`: finiteness of the set of nontrivial degrees.
- `PaperLib.GradedModuleWithEndo.zero`, `PaperLib.GradedModuleWithEndo.constObj`,
  `PaperLib.GradedModuleWithEndo.single`, `PaperLib.GradedModuleWithEndo.shift`,
  `PaperLib.GradedModuleWithEndo.twist`, `PaperLib.GradedModuleWithEndo.totalObj`,
  `PaperLib.GradedModuleWithEndo.prodObj`, `PaperLib.GradedModuleWithEndo.piObj`,
  `PaperLib.GradedModuleWithEndo.DegSplitIdx`, `PaperLib.GradedModuleWithEndo.kroneckerTensorObj`:
  zero, constant, single-degree, shifted, twisted, total, direct-sum, and graded Kronecker tensor
  constructions.
- `PaperLib.GradedModuleWithEndo.IsEvenGraded`: vanishing of odd-degree components.
- `PaperLib.GradedModuleWithEndo.IsSemisimpleGraded`: degreewise semisimplicity.

## Main results

- `PaperLib.GradedModuleWithEndo.HasBoundedSupport.totalObj_finite`,
  `PaperLib.GradedModuleWithEndo.hasBoundedSupport_of_finite_totalObj`,
  `PaperLib.GradedModuleWithEndo.bijective_totalObj_endo_iff`,
  `PaperLib.GradedModuleWithEndo.nontrivial_totalObj_iff`: finite-generation, bijectivity, and
  nontriviality criteria on `totalObj`.
- `PaperLib.GradedModuleWithEndo.HasBoundedSupport.kronecker_summands`,
  `PaperLib.GradedModuleWithEndo.HasBoundedSupport.kroneckerTensorObj`: bounded-support closure of
  the graded Kronecker tensor product.
- `PaperLib.GradedModuleWithEndo.isEvenGraded_single_zero`,
  `PaperLib.GradedModuleWithEndo.not_isEvenGraded_single_one_idEndo`,
  `PaperLib.GradedModuleWithEndo.IsEvenGraded.kroneckerTensorObj`: witnesses and monoidal closure
  for evenness.
- `PaperLib.GradedModuleWithEndo.isSemisimpleGraded_single_iff`,
  `PaperLib.GradedModuleWithEndo.isSemisimpleGraded_iff_isSemisimple_totalObj`,
  `PaperLib.GradedModuleWithEndo.IsSemisimpleGraded.piObj`,
  `PaperLib.GradedModuleWithEndo.IsSemisimpleGraded.kroneckerTensorObj`: degreewise semisimplicity
  characterizations, equivalence with total-space semisimplicity over fields, and closure under
  finite graded direct sums and graded Kronecker tensor products.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §3 & §11, ISBN 3-540-64243-9, Zbl 0904.00001.
* [P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*][egno15] (2015),
  Mathematical Surveys and Monographs 205, American Mathematical Society, doi:10.1090/surv/205,
  ISBN 978-1-4704-3441-0.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics 211 (3rd ed.),
  Springer-Verlag, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
-/

public section

namespace PaperLib

section CommRingGraded

universe u

open TensorProduct

/- An object of `GradedModuleWithEndo R` bundles a `ℤ`-indexed family of `ModuleWithEndo.{u} R`
objects, so the structure itself lives in `Type (u + 1)`. -/
/-- A $\mathbb{Z}$-graded module with degree-preserving endomorphism over a commutative ring $R$,
represented by its $\mathbb{Z}$-indexed family of degree components `piece i : ModuleWithEndo R`. -/
@[ext]
structure GradedModuleWithEndo (R : Type u) [CommRing R] : Type (u + 1) where
  /-- Degree-$i$ component $(X^i, f^i)$ as an object of `ModuleWithEndo R`. -/
  piece : ℤ → ModuleWithEndo.{u} R

namespace GradedModuleWithEndo

variable {R : Type u} [CommRing R]

/-- A $\mathbb{Z}$-graded object $X$ has *bounded support* if only finitely many degrees
$i \in \mathbb{Z}$ have nontrivial underlying $R$-module `(X.piece i).M`. -/
@[expose]
def HasBoundedSupport (X : GradedModuleWithEndo.{u} R) : Prop :=
  Set.Finite {i : ℤ | Nontrivial (X.piece i).M}

/-- Equational unfolding of `HasBoundedSupport`. -/
lemma hasBoundedSupport_def (X : GradedModuleWithEndo.{u} R) :
    X.HasBoundedSupport = Set.Finite {i : ℤ | Nontrivial (X.piece i).M} :=
  rfl

/-- Unfolding characterization of `HasBoundedSupport`. -/
@[simp, grind =]
lemma hasBoundedSupport_iff {X : GradedModuleWithEndo.{u} R} :
    X.HasBoundedSupport ↔ Set.Finite {i : ℤ | Nontrivial (X.piece i).M} :=
  Iff.rfl

variable (R) in
/-- Subsingleton zero object `(PUnit, 0)` in `ModuleWithEndo R`. -/
abbrev zeroPUnit : ModuleWithEndo.{u} R where
  M := PUnit.{u + 1}
  endo := 0

variable (R) in
/-- Equational unfolding of `zeroPUnit R`. -/
lemma zeroPUnit_def : zeroPUnit R = { M := PUnit.{u + 1}, endo := 0 } :=
  rfl

variable (R) in
/-- Underlying carrier of `zeroPUnit R`. -/
lemma zeroPUnit_M : (zeroPUnit R).M = PUnit.{u + 1} :=
  rfl

variable (R) in
/-- Distinguished endomorphism of `zeroPUnit R`. -/
@[simp, grind =]
lemma zeroPUnit_endo : (zeroPUnit R).endo = 0 :=
  rfl

variable (R) in
/-- The zero graded object, placing the subsingleton zero module `zeroPUnit R` in every degree. -/
abbrev zero : GradedModuleWithEndo.{u} R where
  piece _ := zeroPUnit R

variable (R) in
/-- `GradedModuleWithEndo R` is inhabited by `zero R`. -/
instance instInhabited : Inhabited (GradedModuleWithEndo.{u} R) :=
  ⟨zero R⟩

variable (R) in
/-- Equational unfolding of `zero R`. -/
lemma zero_def : zero R = { piece := fun _ ↦ zeroPUnit R } :=
  rfl

variable (R) in
/-- Degree-$i$ component of `zero R`. -/
@[simp]
lemma zero_piece (i : ℤ) : (zero R).piece i = zeroPUnit R :=
  rfl

/-- The zero graded object has bounded support. -/
lemma hasBoundedSupport_zero : (zero R).HasBoundedSupport :=
  Set.Finite.subset Set.finite_empty fun _ hi ↦ not_nontrivial PUnit hi

/-- Constant graded object placing the same $V \in \mathrm{Mod}_R^{\mathrm{end}}$ in every degree
$i \in \mathbb{Z}$. -/
abbrev constObj (V : ModuleWithEndo.{u} R) : GradedModuleWithEndo.{u} R where
  piece _ := V

/-- Equational unfolding of `constObj`. -/
lemma constObj_def (V : ModuleWithEndo.{u} R) :
    constObj V = { piece := fun _ ↦ V } :=
  rfl

/-- Degree-$i$ component of `constObj V`. -/
@[simp]
lemma constObj_piece (V : ModuleWithEndo.{u} R) (i : ℤ) :
    (constObj V).piece i = V :=
  rfl

/-- Non-tautology of `HasBoundedSupport`: placing an object $V$ with nontrivial underlying module
in every degree of $\mathbb{Z}$ does not have bounded support. -/
lemma not_hasBoundedSupport_constObj (V : ModuleWithEndo.{u} R) [hV : Nontrivial V.M] :
    ¬ (constObj V).HasBoundedSupport := by
  intro hfin
  have huniv : {i : ℤ | Nontrivial ((constObj V).piece i).M} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ hV
  rw [hasBoundedSupport_iff, huniv] at hfin
  exact Set.infinite_univ hfin

/-- Concentration of an ungraded object $V \in \mathrm{Mod}_R^{\mathrm{end}}$ in a single degree
$d \in \mathbb{Z}$, with `zeroPUnit R` in all degrees $i \ne d$. -/
@[expose]
def single (d : ℤ) (V : ModuleWithEndo.{u} R) : GradedModuleWithEndo.{u} R where
  piece i := if i = d then V else zeroPUnit R

/-- Equational unfolding of `single`. -/
lemma single_def (d : ℤ) (V : ModuleWithEndo.{u} R) :
    single d V = { piece := fun i ↦ if i = d then V else zeroPUnit R } :=
  rfl

/-- Degree-$i$ component of `single d V`. -/
lemma single_piece (d i : ℤ) (V : ModuleWithEndo.{u} R) :
    (single d V).piece i = if i = d then V else zeroPUnit R :=
  rfl

/-- Degree-$d$ component of `single d V` equals `V`. -/
@[simp, grind =]
lemma single_piece_self (d : ℤ) (V : ModuleWithEndo.{u} R) :
    (single d V).piece d = V := by
  simp [single_piece]

/-- Off-degree components of `single d V` equal `zeroPUnit R`. -/
@[grind =]
lemma single_piece_of_ne {i d : ℤ} (h : i ≠ d) (V : ModuleWithEndo.{u} R) :
    (single d V).piece i = zeroPUnit R := by
  simp [single_piece, h]

/-- Every single-degree concentration `single d V` has bounded support. -/
lemma hasBoundedSupport_single (d : ℤ) (V : ModuleWithEndo.{u} R) :
    (single d V).HasBoundedSupport :=
  Set.Finite.subset (Set.finite_singleton d) fun i hi ↦ by
    by_contra hid
    have hid' : i ≠ d := Set.notMem_singleton_iff.mp hid
    rw [Set.mem_ofPred_eq, single_piece_of_ne hid'] at hi
    exact not_nontrivial PUnit hi

/-- Cohomological degree shift $X[m]$ with degree-$i$ component $(X[m])^i = X^{i + m}$. -/
abbrev shift (X : GradedModuleWithEndo.{u} R) (m : ℤ) : GradedModuleWithEndo.{u} R where
  piece i := X.piece (i + m)

/-- Equational unfolding of `shift`. -/
lemma shift_def (X : GradedModuleWithEndo.{u} R) (m : ℤ) :
    X.shift m = { piece := fun i ↦ X.piece (i + m) } :=
  rfl

/-- Degree-$i$ component of `X.shift m`. -/
@[simp, grind =]
lemma shift_piece (X : GradedModuleWithEndo.{u} R) (m i : ℤ) :
    (X.shift m).piece i = X.piece (i + m) :=
  rfl

/-- Cohomological degree shifts preserve `HasBoundedSupport`. -/
lemma HasBoundedSupport.shift {X : GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (m : ℤ) :
    (X.shift m).HasBoundedSupport :=
  hX.preimage (f := fun i : ℤ ↦ i + m) (add_left_injective m).injOn

/-- Scalar twist of the distinguished endomorphism in every degree by $c \in R$. -/
abbrev twist (X : GradedModuleWithEndo.{u} R) (c : R) : GradedModuleWithEndo.{u} R where
  piece i := { M := (X.piece i).M, endo := c • (X.piece i).endo }

/-- Equational unfolding of `twist`. -/
lemma twist_def (X : GradedModuleWithEndo.{u} R) (c : R) :
    X.twist c = { piece := fun i ↦ { M := (X.piece i).M, endo := c • (X.piece i).endo } } :=
  rfl

/-- Degree-$i$ component of `X.twist c`. -/
lemma twist_piece (X : GradedModuleWithEndo.{u} R) (c : R) (i : ℤ) :
    (X.twist c).piece i = { M := (X.piece i).M, endo := c • (X.piece i).endo } :=
  rfl

/-- Underlying $R$-module of `(X.twist c).piece i`. -/
lemma twist_piece_M (X : GradedModuleWithEndo.{u} R) (c : R) (i : ℤ) :
    ((X.twist c).piece i).M = (X.piece i).M :=
  rfl

/-- Distinguished endomorphism of `(X.twist c).piece i`. -/
@[simp, grind =]
lemma twist_piece_endo (X : GradedModuleWithEndo.{u} R) (c : R) (i : ℤ) :
    ((X.twist c).piece i).endo = c • (X.piece i).endo :=
  rfl

/-- Scalar twists preserve `HasBoundedSupport`. -/
lemma HasBoundedSupport.twist {X : GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (c : R) :
    (X.twist c).HasBoundedSupport :=
  hX

/-- Total ungraded object $\bigoplus_{i \in \mathbb{Z}} X^i \in \mathrm{Mod}_R^{\mathrm{end}}$. -/
noncomputable abbrev totalObj (X : GradedModuleWithEndo.{u} R) : ModuleWithEndo.{u} R :=
  ModuleWithEndo.directSumObj fun k : ULift.{u} ℤ ↦ X.piece k.down

/-- Equational unfolding of `totalObj`. -/
lemma totalObj_def (X : GradedModuleWithEndo.{u} R) :
    X.totalObj = ModuleWithEndo.directSumObj fun k : ULift.{u} ℤ ↦ X.piece k.down :=
  rfl

/-- If $X$ has bounded support and degreewise finitely generated modules, then `X.totalObj.M` is
finitely generated over $R$. -/
lemma HasBoundedSupport.totalObj_finite {X : GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) [∀ i : ℤ, Module.Finite R (X.piece i).M] :
    Module.Finite R X.totalObj.M :=
  ModuleWithEndo.directSumObj_finite_of_bddSupport _
    (hX.preimage (f := ULift.down) Equiv.ulift.injective.injOn)

/-- Conversely, if `X.totalObj.M` is finitely generated over $R$, then $X$ has bounded support. -/
lemma hasBoundedSupport_of_finite_totalObj (X : GradedModuleWithEndo.{u} R)
    [Module.Finite R X.totalObj.M] :
    X.HasBoundedSupport := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := X.totalObj.M)
  let U : Finset ℤ := S.biUnion fun m ↦ m.support.image ULift.down
  refine U.finite_toSet.subset fun i hi ↦ ?_
  by_contra hiU
  have hzero_on_S : ∀ m ∈ (S : Set X.totalObj.M), m (ULift.up i) = 0 := fun m hm ↦ by
    by_contra hmi
    apply hiU
    rw [Finset.mem_coe]
    exact Finset.mem_biUnion.mpr ⟨m, hm,
      Finset.mem_image.mpr ⟨ULift.up i, DFinsupp.mem_support_iff.mpr hmi, rfl⟩⟩
  have hzero_all : ∀ x : X.totalObj.M, x (ULift.up i) = 0 := fun x ↦ by
    have hx : x ∈ Submodule.span R (S : Set X.totalObj.M) := by rw [hS]; trivial
    refine Submodule.span_induction (p := fun y _ ↦ y (ULift.up i) = 0) hzero_on_S (by simp)
      (fun u v _ _ hu hv ↦ by rw [DirectSum.add_apply, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [DirectSum.smul_apply, hu, smul_zero]) hx
  have : Subsingleton (X.piece i).M := ⟨fun u v ↦ by
    have hu := hzero_all
      (DirectSum.lof R (ULift.{u} ℤ) (fun k ↦ (X.piece k.down).M) (ULift.up i) u)
    have hv := hzero_all
      (DirectSum.lof R (ULift.{u} ℤ) (fun k ↦ (X.piece k.down).M) (ULift.up i) v)
    simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same] at hu hv
    exact hu.trans hv.symm⟩
  exact not_nontrivial _ hi

/-- Bijectivity of `X.totalObj.endo` is equivalent to degreewise bijectivity. -/
lemma bijective_totalObj_endo_iff (X : GradedModuleWithEndo.{u} R) :
    Function.Bijective X.totalObj.endo ↔ ∀ i : ℤ, Function.Bijective (X.piece i).endo :=
  (ModuleWithEndo.bijective_directSumObj_endo_iff _).trans Equiv.ulift.forall_congr_left

/-- Nontriviality of `X.totalObj.M` is equivalent to nontriviality in at least one degree. -/
lemma nontrivial_totalObj_iff (X : GradedModuleWithEndo.{u} R) :
    Nontrivial X.totalObj.M ↔ ∃ i : ℤ, Nontrivial (X.piece i).M :=
  (ModuleWithEndo.nontrivial_directSumObj_iff _).trans Equiv.ulift.exists_congr_left

/-- Nontriviality of `(single d V).totalObj.M` whenever `V.M` is nontrivial. -/
lemma nontrivial_totalObj_single (d : ℤ) (V : ModuleWithEndo.{u} R) [hV : Nontrivial V.M] :
    Nontrivial (single d V).totalObj.M :=
  (nontrivial_totalObj_iff _).mpr ⟨d, by rw [single_piece_self]; exact hV⟩

/-- Binary graded direct sum with degree-$i$ component $(X \oplus Y)^i = X^i \times Y^i$. -/
abbrev prodObj (X Y : GradedModuleWithEndo.{u} R) : GradedModuleWithEndo.{u} R where
  piece i := (X.piece i).prodObj (Y.piece i)

/-- Equational unfolding of `prodObj`. -/
lemma prodObj_def (X Y : GradedModuleWithEndo.{u} R) :
    X.prodObj Y = { piece := fun i ↦ (X.piece i).prodObj (Y.piece i) } :=
  rfl

/-- Degree-$i$ component of `X.prodObj Y`. -/
@[simp, grind =]
lemma prodObj_piece (X Y : GradedModuleWithEndo.{u} R) (i : ℤ) :
    (X.prodObj Y).piece i = (X.piece i).prodObj (Y.piece i) :=
  rfl

/-- Binary graded direct sums preserve `HasBoundedSupport`. -/
lemma HasBoundedSupport.prodObj {X Y : GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (hY : Y.HasBoundedSupport) :
    (X.prodObj Y).HasBoundedSupport :=
  (hX.union hY).subset fun i hi ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have : Subsingleton (X.piece i).M := not_nontrivial_iff_subsingleton.mp hnot.1
    have : Subsingleton (Y.piece i).M := not_nontrivial_iff_subsingleton.mp hnot.2
    exact not_nontrivial ((X.piece i).M × (Y.piece i).M) hi

/-- Indexed graded direct product (modeling finite graded direct sums when `[Finite ι]`), with
degree-$i$ component $(\prod_{a \in \iota} X_a)^i = \prod_{a \in \iota} X_a^i$. -/
abbrev piObj {ι : Type u} (X : ι → GradedModuleWithEndo.{u} R) :
    GradedModuleWithEndo.{u} R where
  piece i := ModuleWithEndo.piObj fun a ↦ (X a).piece i

/-- Equational unfolding of `piObj`. -/
lemma piObj_def {ι : Type u} (X : ι → GradedModuleWithEndo.{u} R) :
    piObj X = { piece := fun i ↦ ModuleWithEndo.piObj fun a ↦ (X a).piece i } :=
  rfl

/-- Degree-$i$ component of `piObj X`. -/
@[simp]
lemma piObj_piece {ι : Type u} (X : ι → GradedModuleWithEndo.{u} R) (i : ℤ) :
    (piObj X).piece i = ModuleWithEndo.piObj fun a ↦ (X a).piece i :=
  rfl

/-- Finite indexed graded direct sums preserve `HasBoundedSupport`. -/
lemma HasBoundedSupport.piObj {ι : Type u} [Finite ι] {X : ι → GradedModuleWithEndo.{u} R}
    (hX : ∀ a : ι, (X a).HasBoundedSupport) :
    (piObj X).HasBoundedSupport :=
  (Set.finite_iUnion fun a ↦ hX a).subset fun i hi ↦ by
    by_contra hnot
    have : ∀ a : ι, Subsingleton ((X a).piece i).M := fun a ↦
      not_nontrivial_iff_subsingleton.mp fun ha ↦ hnot (Set.mem_iUnion.mpr ⟨a, ha⟩)
    exact not_nontrivial (∀ a : ι, ((X a).piece i).M) hi

/-- Index type in `Type u` for the degree-$k$ Künneth summands $(i, j) \in \mathbb{Z} \times
\mathbb{Z}$ satisfying $i + j = k$. -/
@[ext]
structure DegSplitIdx (k : ℤ) : Type u where
  /-- Left degree index (lifted to `Type u`). -/
  left : ULift.{u} ℤ
  /-- Right degree index (lifted to `Type u`). -/
  right : ULift.{u} ℤ
  /-- Degree sum constraint `left.down + right.down = k`. -/
  sum_eq : left.down + right.down = k
  deriving DecidableEq

private lemma nontrivial_left_of_nontrivial_tensor {M₁ M₂ : Type u} [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] (h : Nontrivial (M₁ ⊗[R] M₂)) :
    Nontrivial M₁ := by
  by_contra h1
  have : Subsingleton M₁ := not_nontrivial_iff_subsingleton.mp h1
  exact not_nontrivial _ h

private lemma nontrivial_right_of_nontrivial_tensor {M₁ M₂ : Type u} [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] (h : Nontrivial (M₁ ⊗[R] M₂)) :
    Nontrivial M₂ := by
  by_contra h2
  have : Subsingleton M₂ := not_nontrivial_iff_subsingleton.mp h2
  exact not_nontrivial _ h

/-- For bounded-support graded objects $X$ and $Y$, each degree-$k$ Künneth direct sum has finitely
many nontrivial tensor summands. -/
lemma HasBoundedSupport.kronecker_summands {X Y : GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (hY : Y.HasBoundedSupport) (k : ℤ) :
    Set.Finite {p : DegSplitIdx.{u} k |
      Nontrivial (((X.piece p.left.down).kroneckerTensorObj (Y.piece p.right.down)).M)} := by
  have h1 : Set.Finite {q : ℤ × ℤ | Nontrivial (X.piece q.1).M ∧ Nontrivial (Y.piece q.2).M} :=
    hX.prod hY
  have hinj : Function.Injective (fun p : DegSplitIdx.{u} k ↦ (p.left.down, p.right.down)) := by
    intro p q h
    rcases p with ⟨⟨i₁⟩, ⟨j₁⟩, _⟩
    rcases q with ⟨⟨i₂⟩, ⟨j₂⟩, _⟩
    simp only [Prod.mk.injEq] at h
    simp [h]
  refine (h1.preimage hinj.injOn).subset fun p hp ↦
    ⟨nontrivial_left_of_nontrivial_tensor hp, nontrivial_right_of_nontrivial_tensor hp⟩

/-- Graded multiplicative Kronecker tensor product with degree-$k$ component
$\bigoplus_{i + j = k} (X^i \otimes^{\mathrm{Kr}}_R Y^j)$. -/
noncomputable abbrev kroneckerTensorObj (X Y : GradedModuleWithEndo.{u} R) :
    GradedModuleWithEndo.{u} R where
  piece k := ModuleWithEndo.directSumObj fun p : DegSplitIdx.{u} k ↦
    (X.piece p.left.down).kroneckerTensorObj (Y.piece p.right.down)

/-- Equational unfolding of `kroneckerTensorObj`. -/
lemma kroneckerTensorObj_def (X Y : GradedModuleWithEndo.{u} R) :
    X.kroneckerTensorObj Y =
      { piece := fun k ↦ ModuleWithEndo.directSumObj fun p : DegSplitIdx.{u} k ↦
          (X.piece p.left.down).kroneckerTensorObj (Y.piece p.right.down) } :=
  rfl

/-- Degree-$k$ component of `X.kroneckerTensorObj Y`. -/
@[simp]
lemma kroneckerTensorObj_piece (X Y : GradedModuleWithEndo.{u} R) (k : ℤ) :
    (X.kroneckerTensorObj Y).piece k =
      ModuleWithEndo.directSumObj fun p : DegSplitIdx.{u} k ↦
        (X.piece p.left.down).kroneckerTensorObj (Y.piece p.right.down) :=
  rfl

/-- Graded Kronecker tensor products preserve `HasBoundedSupport`. -/
lemma HasBoundedSupport.kroneckerTensorObj {X Y : GradedModuleWithEndo.{u} R}
    (hX : X.HasBoundedSupport) (hY : Y.HasBoundedSupport) :
    (X.kroneckerTensorObj Y).HasBoundedSupport := by
  refine (Set.Finite.image2 (· + ·) hX hY).subset fun k hk ↦ ?_
  obtain ⟨p, hp⟩ := (ModuleWithEndo.nontrivial_directSumObj_iff _).mp hk
  exact ⟨p.left.down, nontrivial_left_of_nontrivial_tensor hp,
    p.right.down, nontrivial_right_of_nontrivial_tensor hp, p.sum_eq⟩

/-- A $\mathbb{Z}$-graded object is *even-graded* if all odd-degree components have subsingleton
underlying $R$-modules. -/
@[expose]
def IsEvenGraded (X : GradedModuleWithEndo.{u} R) : Prop :=
  ∀ i : ℤ, Odd i → Subsingleton (X.piece i).M

/-- Equational unfolding of `IsEvenGraded`. -/
lemma isEvenGraded_def (X : GradedModuleWithEndo.{u} R) :
    X.IsEvenGraded = ∀ i : ℤ, Odd i → Subsingleton (X.piece i).M :=
  rfl

/-- Unfolding characterization of `IsEvenGraded`. -/
@[grind =]
lemma isEvenGraded_iff {X : GradedModuleWithEndo.{u} R} :
    X.IsEvenGraded ↔ ∀ i : ℤ, Odd i → Subsingleton (X.piece i).M :=
  Iff.rfl

/-- The zero graded object is even-graded. -/
lemma isEvenGraded_zero : (zero R).IsEvenGraded :=
  fun i _ ↦ by rw [zero_piece]; infer_instance

/-- Any object concentrated in degree $0$ is even-graded. -/
lemma isEvenGraded_single_zero (V : ModuleWithEndo.{u} R) :
    (single 0 V).IsEvenGraded := fun i ⟨k, hk⟩ ↦ by
  rw [single_piece_of_ne (by omega)]; infer_instance

/-- Concentrating a nontrivial object $V$ in any odd degree $d$ yields a graded object that is not
even-graded. -/
lemma not_isEvenGraded_single_of_odd {d : ℤ} (hd : Odd d) (V : ModuleWithEndo.{u} R)
    [hV : Nontrivial V.M] :
    ¬ (single d V).IsEvenGraded := by
  intro h
  have hnt : Nontrivial ((single d V).piece d).M := by
    rw [single_piece_self]
    exact hV
  have := h d hd
  exact not_nontrivial _ hnt

/-- Non-tautology of `IsEvenGraded` on a nontrivial graded object: over any nontrivial commutative
ring $R$, `single 1 (ModuleWithEndo.idEndo R)` is not even-graded. -/
lemma not_isEvenGraded_single_one_idEndo [Nontrivial R] :
    ¬ (single 1 (ModuleWithEndo.idEndo R)).IsEvenGraded :=
  not_isEvenGraded_single_of_odd odd_one (ModuleWithEndo.idEndo R)

/-- Binary graded direct sums preserve `IsEvenGraded`. -/
lemma IsEvenGraded.prodObj {X Y : GradedModuleWithEndo.{u} R}
    (hX : X.IsEvenGraded) (hY : Y.IsEvenGraded) :
    (X.prodObj Y).IsEvenGraded := fun i hi ↦ by
  rw [prodObj_piece, ModuleWithEndo.prodObj_M]
  have := hX i hi; have := hY i hi; infer_instance

/-- Indexed graded direct sums preserve `IsEvenGraded`. -/
lemma IsEvenGraded.piObj {ι : Type u} {X : ι → GradedModuleWithEndo.{u} R}
    (hX : ∀ a : ι, (X a).IsEvenGraded) :
    (piObj X).IsEvenGraded := fun i hi ↦ by
  rw [piObj_piece, ModuleWithEndo.piObj_M]
  have : ∀ a, Subsingleton ((X a).piece i).M := fun a ↦ hX a i hi; infer_instance

/-- Even degree shifts preserve `IsEvenGraded`. -/
lemma IsEvenGraded.shift_two_mul {X : GradedModuleWithEndo.{u} R}
    (hX : X.IsEvenGraded) (m : ℤ) :
    (X.shift (2 * m)).IsEvenGraded := fun i ⟨k, hk⟩ ↦
  hX (i + 2 * m) ⟨k + m, by omega⟩

/-- Scalar twists preserve `IsEvenGraded`. -/
lemma IsEvenGraded.twist {X : GradedModuleWithEndo.{u} R}
    (hX : X.IsEvenGraded) (c : R) :
    (X.twist c).IsEvenGraded :=
  hX

/-- Graded Kronecker tensor products preserve `IsEvenGraded`. -/
theorem IsEvenGraded.kroneckerTensorObj {X Y : GradedModuleWithEndo.{u} R}
    (hX : X.IsEvenGraded) (hY : Y.IsEvenGraded) :
    (X.kroneckerTensorObj Y).IsEvenGraded := by
  intro k hk
  by_contra hnot
  obtain ⟨⟨⟨i⟩, ⟨j⟩, (hij : i + j = k)⟩, hp⟩ :=
    (ModuleWithEndo.nontrivial_directSumObj_iff _).mp (not_subsingleton_iff_nontrivial.mp hnot)
  rcases Int.even_or_odd i with ⟨a, rfl⟩ | hoi
  · have hoj : Odd j := by rcases hk with ⟨c, hc⟩; exact ⟨c - a, by omega⟩
    have := hY j hoj
    exact not_nontrivial _ (nontrivial_right_of_nontrivial_tensor hp)
  · have := hX i hoi
    exact not_nontrivial _ (nontrivial_left_of_nontrivial_tensor hp)

/-- A $\mathbb{Z}$-graded object is *degreewise semisimple* (`IsSemisimpleGraded`) if
`(X.piece i).endo` satisfies `ModuleWithEndo.IsSemisimple` in every degree $i \in \mathbb{Z}$. -/
@[expose]
def IsSemisimpleGraded (X : GradedModuleWithEndo.{u} R) : Prop :=
  ∀ i : ℤ, ModuleWithEndo.IsSemisimple (X.piece i).endo

/-- Equational unfolding of `IsSemisimpleGraded`. -/
lemma isSemisimpleGraded_def (X : GradedModuleWithEndo.{u} R) :
    X.IsSemisimpleGraded = ∀ i : ℤ, ModuleWithEndo.IsSemisimple (X.piece i).endo :=
  rfl

/-- Unfolding characterization of `IsSemisimpleGraded`. -/
@[grind =]
lemma isSemisimpleGraded_iff {X : GradedModuleWithEndo.{u} R} :
    X.IsSemisimpleGraded ↔ ∀ i : ℤ, ModuleWithEndo.IsSemisimple (X.piece i).endo :=
  Iff.rfl

/-- The zero graded object is degreewise semisimple. -/
lemma isSemisimpleGraded_zero : (zero R).IsSemisimpleGraded :=
  fun i ↦ by rw [zero_piece]; exact ModuleWithEndo.isSemisimple_of_subsingleton _

/-- A single-degree concentration `single d V` is degreewise semisimple if and only if `V.endo` is
semisimple. -/
lemma isSemisimpleGraded_single_iff (d : ℤ) (V : ModuleWithEndo.{u} R) :
    (single d V).IsSemisimpleGraded ↔ ModuleWithEndo.IsSemisimple V.endo := by
  refine ⟨fun h ↦ ?_, fun hV i ↦ ?_⟩
  · have hd := h d
    rwa [single_piece_self] at hd
  · by_cases hid : i = d
    · subst hid
      rwa [single_piece_self]
    · rw [single_piece_of_ne hid]
      exact ModuleWithEndo.isSemisimple_of_subsingleton _

/-- Non-vacuity of `IsSemisimpleGraded`: concentrating `ModuleWithEndo.idEndo R` in any degree $d$
is degreewise semisimple. -/
lemma isSemisimpleGraded_single_idEndo (d : ℤ) :
    (single d (ModuleWithEndo.idEndo R)).IsSemisimpleGraded :=
  (isSemisimpleGraded_single_iff d _).mpr ModuleWithEndo.isSemisimple_id_of_free

/-- Non-tautology of `IsSemisimpleGraded`: over any nontrivial reduced commutative ring $R$,
concentrating `ModuleWithEndo.nilpotentTwoByTwo R` in degree $d$ is not degreewise semisimple. -/
lemma not_isSemisimpleGraded_single_nilpotentTwoByTwo [IsReduced R] [Nontrivial R] (d : ℤ) :
    ¬ (single d (ModuleWithEndo.nilpotentTwoByTwo R)).IsSemisimpleGraded :=
  fun h ↦ ModuleWithEndo.not_isSemisimple_nilpotentTwoByTwo R
    ((isSemisimpleGraded_single_iff d _).mp h)

/-- Cohomological degree shifts preserve `IsSemisimpleGraded`. -/
lemma IsSemisimpleGraded.shift {X : GradedModuleWithEndo.{u} R}
    (hX : X.IsSemisimpleGraded) (m : ℤ) :
    (X.shift m).IsSemisimpleGraded := fun i ↦ hX (i + m)

/-- Scalar twists preserve `IsSemisimpleGraded`. -/
lemma IsSemisimpleGraded.twist {X : GradedModuleWithEndo.{u} R}
    (hX : X.IsSemisimpleGraded) (c : R) :
    (X.twist c).IsSemisimpleGraded := fun i ↦ by
  rcases hX i with ⟨ι, b, μ, hb⟩
  exact ⟨ι, b, fun j ↦ c * μ j, fun j ↦ by simp [hb j, smul_smul]⟩

/-- Binary graded direct sums preserve `IsSemisimpleGraded`. -/
lemma IsSemisimpleGraded.prodObj {X Y : GradedModuleWithEndo.{u} R}
    (hX : X.IsSemisimpleGraded) (hY : Y.IsSemisimpleGraded) :
    (X.prodObj Y).IsSemisimpleGraded := fun i ↦
  ModuleWithEndo.isSemisimple_prodObj (hX i) (hY i)

end GradedModuleWithEndo

end CommRingGraded

section FieldGraded

universe u

namespace GradedModuleWithEndo

variable {K : Type u} [Field K]

/-- Over a field $K$, `X.IsSemisimpleGraded` is equivalent to `X.totalObj.endo` satisfying
`ModuleWithEndo.IsSemisimple`. -/
theorem isSemisimpleGraded_iff_isSemisimple_totalObj (X : GradedModuleWithEndo.{u} K) :
    X.IsSemisimpleGraded ↔ ModuleWithEndo.IsSemisimple X.totalObj.endo :=
  ⟨fun hss ↦ ModuleWithEndo.isSemisimple_directSumObj _ fun k ↦ hss k.down,
   fun hss i ↦ ModuleWithEndo.isSemisimple_of_surjective_hom
     (ModuleWithEndo.directSumComponentHom _ (ULift.up i))
     (ModuleWithEndo.directSumComponentHom_surjective _ (ULift.up i)) hss⟩

/-- Finite indexed graded direct sums over a field $K$ preserve `IsSemisimpleGraded`. -/
lemma IsSemisimpleGraded.piObj {ι : Type u} [Finite ι] {X : ι → GradedModuleWithEndo.{u} K}
    (hX : ∀ a : ι, (X a).IsSemisimpleGraded) :
    (piObj X).IsSemisimpleGraded := fun i ↦
  ModuleWithEndo.isSemisimple_piObj _ fun a ↦ hX a i

/-- Graded Kronecker tensor products over a field $K$ preserve `IsSemisimpleGraded`. -/
theorem IsSemisimpleGraded.kroneckerTensorObj {X Y : GradedModuleWithEndo.{u} K}
    (hX : X.IsSemisimpleGraded) (hY : Y.IsSemisimpleGraded) :
    (X.kroneckerTensorObj Y).IsSemisimpleGraded := fun _ ↦
  ModuleWithEndo.isSemisimple_directSumObj _ fun p ↦
    ModuleWithEndo.isSemisimple_kroneckerTensorObj (hX p.left.down) (hY p.right.down)

end GradedModuleWithEndo

end FieldGraded

end PaperLib
