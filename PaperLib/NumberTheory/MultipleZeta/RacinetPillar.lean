module

public import PaperLib.NumberTheory.MultipleZeta.RacinetStructure
public import PaperLib.NumberTheory.MultipleZeta.RacinetDualPolynomial

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.Maps
import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.MultipleZeta.RacinetLieBridge
import PaperLib.NumberTheory.MultipleZeta.RacinetTakeuchiAntipode
import PaperLib.NumberTheory.MultipleZeta.RacinetTorsorSplitting

/-!
# Racinet's Double Shuffle Action Pillar and Structural Consequences

This module isolates a single atomic peer-reviewed pillar of Racinet (*Doubles mélanges des
polylogarithmes multiples aux racines de l'unité*, *Publ. Math. IHÉS* **95** (2002), 185–231,
DOI: `10.1007/s102400200004`, Theorem I and §3.2):

- `PaperLib.MultipleZeta.isInDM_iharaMul_of_isInDMZero`: for every commutative $\mathbb{Q}$-algebra
  $R$, left Ihara multiplication by $G \in \mathsf{DM}_0(R)$ preserves Racinet's double shuffle
  scheme $\mathsf{DM}(R)$.

From this single pillar (together with the unconditional constructions in
`RacinetTakeuchiAntipode`, `RacinetLieBridge`, `RacinetEulerianIdempotent`, `RacinetMilnorMoore`,
`RacinetWeightLift`, `RacinetAnalyticPoint`, `RacinetTorsorSplitting`, `RacinetStructure`, and
`RacinetDualPolynomial`), this module formally proves all three classical structural theorems and
their canonical `@[megatheorem_corollary]` consequences, as well as unconditional base cases,
nontrivial witnesses, and hypothesis-sharpness counterexamples proved under standard Lean axioms:

1. `PaperLib.MultipleZeta.isInDMZero_iharaMul_and_iharaInv`: closure of $\mathsf{DM}_0(R)$ under
   the Ihara product $\circledast$ and Ihara inversion $(-)^{\circledast -1}$ (via Takeuchi's
   antipode), yielding the genuine `Group (DoubleShuffleZeroSet R)` structure
   `PaperLib.MultipleZeta.groupDoubleShuffleZeroSet`, Goncharov's weight-graded commutative Hopf
   algebra on `FormalMZVZeroAlgebra` (`PaperLib.MultipleZeta.goncharovComul`,
   `PaperLib.MultipleZeta.goncharovAntipode`, `PaperLib.MultipleZeta.goncharovCoalgebra`,
   `PaperLib.MultipleZeta.goncharovBialgebra`, `PaperLib.MultipleZeta.goncharovHopfAlgebra`), and
   weight compatibility `PaperLib.MultipleZeta.goncharovComul_mem_tensorWeight`.
2. `PaperLib.MultipleZeta.dm0Submodule_lie_mem`: closure of $\mathfrak{dm}_0$ under the Ihara Lie
   bracket (via infinitesimal commutators in
   $\mathbb{Q}[\varepsilon_1,\varepsilon_2]/(\varepsilon_1^2, \varepsilon_2^2)$), yielding the
   `LieSubalgebra ℚ IharaLie` `PaperLib.MultipleZeta.dm0Lie`.
3. `PaperLib.MultipleZeta.exists_formalMZVAlgebra_algEquiv_polyTensorUEADual`: splitting isomorphism
   $\mathcal{Z}^f \simeqₐ[\mathbb{Q}] \mathbb{Q}[X] \otimes_{\mathbb{Q}}
   \mathcal{U}(L)^\vee$ sending $\zeta^f(2) \mapsto X \otimes 1$ for any Lie subalgebra
   $L \le \mathrm{IharaLie}$ with underlying submodule $\mathfrak{dm}_0$ (via Cartier–Milnor–Moore
   duality, the analytic real point in $\mathsf{DM}_1(\mathbb{R})$, pro-unipotent descent to an
   even rational point in $\mathsf{DM}_1(\mathbb{Q})$, and $\mathsf{DM}_0$-torsor splitting),
   yielding polynomiality `PaperLib.MultipleZeta.exists_formalMZVAlgebra_algEquiv_mvPolynomial` and
   universal nonemptiness of $\mathsf{DM}_\mu(R)$
   (`PaperLib.MultipleZeta.nonempty_doubleShuffleLambdaSet`).
4. Unconditional base cases, nontrivial witnesses, and hypothesis sharpness under standard Lean
   axioms (`PaperLib.MultipleZeta.dm0GenThree`, `PaperLib.MultipleZeta.isInDMZero_iharaMul_base`,
   `PaperLib.MultipleZeta.dm0GenThree_spec`, `PaperLib.MultipleZeta.dm0Submodule_lie_mem_of_le_two`,
   `PaperLib.MultipleZeta.exists_nontrivial_dmZero_iharaMul_iharaInv`,
   `PaperLib.MultipleZeta.exists_ne_zero_not_isInDMLambda_iharaMul`,
   `PaperLib.MultipleZeta.bracket_ofWord_xy_dm0GenThree_not_mem_dm0Submodule`, and
   `PaperLib.MultipleZeta.not_exists_formalMZVAlgebra_algEquiv_polyTensorUEADual_bot`).

## Main definitions

- `PaperLib.MultipleZeta.groupDoubleShuffleZeroSet`: Mathlib `Group` structure on
  `DoubleShuffleZeroSet R` under `iharaMul` and `iharaInv`.
- `PaperLib.MultipleZeta.dm0Lie`: Racinet's linearized double shuffle Lie subalgebra
  $\mathfrak{dm}_0 \le \mathrm{IharaLie}$.
- `PaperLib.MultipleZeta.goncharovComul`, `PaperLib.MultipleZeta.goncharovAntipode`,
  `PaperLib.MultipleZeta.goncharovCoalgebra`, `PaperLib.MultipleZeta.goncharovBialgebra`,
  `PaperLib.MultipleZeta.goncharovHopfAlgebra`: Goncharov's weight-graded commutative Hopf
  algebra on `FormalMZVZeroAlgebra`.
- `PaperLib.MultipleZeta.dm0GenThree`: explicit nonzero weight-$3$ Lie polynomial
  $[x, [x, y]] - [y, [x, y]] \in \mathfrak{dm}_0$.

## Main results

- `PaperLib.MultipleZeta.isInDM_iharaMul_of_isInDMZero`: left $\mathsf{DM}_0$-action preserves
  $\mathsf{DM}$.
- `PaperLib.MultipleZeta.isInDMZero_iharaMul_and_iharaInv`,
  `PaperLib.MultipleZeta.isInDMZero_iharaMul`, `PaperLib.MultipleZeta.isInDMZero_iharaInv`.
- `PaperLib.MultipleZeta.dm0Submodule_lie_mem`, `PaperLib.MultipleZeta.mem_dm0Lie_iff`.
- `PaperLib.MultipleZeta.exists_formalMZVAlgebra_algEquiv_polyTensorUEADual`,
  `PaperLib.MultipleZeta.exists_formalMZVAlgebra_algEquiv_polyTensorDM0Dual`.
- `PaperLib.MultipleZeta.goncharovComul_apply_quot_ofWord`,
  `PaperLib.MultipleZeta.goncharovAntipode_apply_quot_ofWord`,
  `PaperLib.MultipleZeta.goncharovComul_mem_tensorWeight`,
  `PaperLib.MultipleZeta.exists_formalMZVAlgebra_algEquiv_mvPolynomial`,
  `PaperLib.MultipleZeta.nonempty_doubleShuffleLambdaSet`.
- `PaperLib.MultipleZeta.isInDMZero_iharaMul_base`, `PaperLib.MultipleZeta.dm0GenThree_spec`,
  `PaperLib.MultipleZeta.dm0Submodule_lie_mem_of_le_two`,
  `PaperLib.MultipleZeta.exists_nontrivial_dmZero_iharaMul_iharaInv`,
  `PaperLib.MultipleZeta.exists_ne_zero_not_isInDMLambda_iharaMul`,
  `PaperLib.MultipleZeta.bracket_ofWord_xy_dm0GenThree_not_mem_dm0Submodule`,
  `PaperLib.MultipleZeta.not_exists_formalMZVAlgebra_algEquiv_polyTensorUEADual_bot`.

Corresponds 1-to-1
(`\label{sec:mz_racinet_pillar}`):
- `\label{thm:mz_racinet_pillar_dm0_action}`:
  `PaperLib.MultipleZeta.isInDM_iharaMul_of_isInDMZero`.
- `\label{thm:mz_racinet_pillar_dm0_closure}`:
  `PaperLib.MultipleZeta.isInDMZero_iharaMul_and_iharaInv`,
  `PaperLib.MultipleZeta.isInDMZero_iharaMul`, `PaperLib.MultipleZeta.isInDMZero_iharaInv`,
  `PaperLib.MultipleZeta.groupDoubleShuffleZeroSet`.
- `\label{thm:mz_racinet_pillar_dm0_lie}`: `PaperLib.MultipleZeta.dm0Submodule_lie_mem`,
  `PaperLib.MultipleZeta.dm0Lie`, `PaperLib.MultipleZeta.mem_dm0Lie_iff`.
- `\label{thm:mz_racinet_pillar_splitting}`:
  `PaperLib.MultipleZeta.exists_formalMZVAlgebra_algEquiv_polyTensorUEADual`,
  `PaperLib.MultipleZeta.exists_formalMZVAlgebra_algEquiv_polyTensorDM0Dual`.
- `\label{cor:mz_racinet_pillar_consequences}`: `PaperLib.MultipleZeta.goncharovComul`,
  `PaperLib.MultipleZeta.goncharovComul_apply_quot_ofWord`,
  `PaperLib.MultipleZeta.goncharovAntipode`,
  `PaperLib.MultipleZeta.goncharovAntipode_apply_quot_ofWord`,
  `PaperLib.MultipleZeta.goncharovCoalgebra`, `PaperLib.MultipleZeta.goncharovBialgebra`,
  `PaperLib.MultipleZeta.goncharovHopfAlgebra`,
  `PaperLib.MultipleZeta.goncharovComul_mem_tensorWeight`,
  `PaperLib.MultipleZeta.exists_formalMZVAlgebra_algEquiv_mvPolynomial`,
  `PaperLib.MultipleZeta.nonempty_doubleShuffleLambdaSet`.
- `\label{prop:mz_racinet_pillar_witnesses}`:
  `PaperLib.MultipleZeta.dm0GenThree`, `PaperLib.MultipleZeta.isInDMZero_iharaMul_base`,
  `PaperLib.MultipleZeta.dm0GenThree_spec`, `PaperLib.MultipleZeta.dm0Submodule_lie_mem_of_le_two`,
  `PaperLib.MultipleZeta.exists_nontrivial_dmZero_iharaMul_iharaInv`,
  `PaperLib.MultipleZeta.exists_ne_zero_not_isInDMLambda_iharaMul`,
  `PaperLib.MultipleZeta.bracket_ofWord_xy_dm0GenThree_not_mem_dm0Submodule`,
  `PaperLib.MultipleZeta.not_exists_formalMZVAlgebra_algEquiv_polyTensorUEADual_bot`.

## References

- G. Racinet (2002), "Doubles mélanges des polylogarithmes multiples aux racines de l'unité",
  *Publications Mathématiques de l'IHÉS* **95**, 185–231 (DOI: `10.1007/s102400200004`).
- J. W. Milnor and J. C. Moore (1965), "On the structure of Hopf algebras",
  *Annals of Mathematics* **81**(2), 211–264 (DOI: `10.2307/1970615`).
- P. Cartier (2007), "A primer of Hopf algebras", in *Frontiers in Number Theory, Physics, and
  Geometry II*, Springer, Berlin, 537–615 (DOI: `10.1007/978-3-540-30308-4_12`).
- K. Ihara, M. Kaneko, and D. Zagier (2006), "Derivation and double shuffle relations for multiple
  zeta values", *Compositio Mathematica* **142**(2), 307–338 (DOI: `10.1112/S0010437X0500182X`).
- H. Furusho (2011), "Double shuffle relation for associators", *Annals of Mathematics* **174**(1),
  341–360 (DOI: `10.4007/annals.2011.174.1.9`).
- J. Zhao (2016), *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*,
  Series on Number Theory and Its Applications **12**, World Scientific
  (DOI: `10.1142/9634`, ISBN `978-981-4689-39-7`).

## Tags

multiple zeta values, double shuffle, Ihara Lie algebra, Goncharov Hopf algebra, Racinet
-/

public section

open MultipleZeta

namespace PaperLib.MultipleZeta

open scoped TensorProduct

/-! ### Section 0: Racinet's $\mathsf{DM}_0$ Left-Action Pillar -/

/-- **Racinet's $\mathsf{DM}_0$ Action Theorem** (G. Racinet, *Doubles mélanges des
polylogarithmes multiples aux racines de l'unité*, *Publ. Math. IHÉS* **95** (2002), 185–231,
DOI: `10.1007/s102400200004`, Theorem I and §3.2): for every commutative $\mathbb{Q}$-algebra $R$,
left Ihara multiplication by $G \in \mathsf{DM}_0(R)$ preserves Racinet's double shuffle locus
$\mathsf{DM}(R)$, i.e., $G \circledast H \in \mathsf{DM}(R)$ whenever $G \in \mathsf{DM}_0(R)$
and $H \in \mathsf{DM}(R)$. -/
megatheorem isInDM_iharaMul_of_isInDMZero.{u}
    (R : Type u) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R}
    (hG : IsInDMZero G) (hH : IsInDM H) :
    IsInDM (iharaMul G H)

/-- Unconditional base case (`G = 1`) of `isInDM_iharaMul_of_isInDMZero`. -/
private theorem isInDM_iharaMul_one_left.{u}
    (R : Type u) [CommRing R] [Algebra ℚ R] {H : DoubleShuffleSeries R} (hH : IsInDM H) :
    IsInDM (iharaMul 1 H) := by
  rw [one_iharaMul]
  exact hH

/-- Unconditional base case (`H = 1`) of `isInDM_iharaMul_of_isInDMZero`. -/
private theorem isInDM_iharaMul_one_right.{u}
    (R : Type u) [CommRing R] [Algebra ℚ R] {G : DoubleShuffleSeries R} (hG : IsInDMZero G) :
    IsInDM (iharaMul G 1) := by
  rw [iharaMul_one]
  exact hG.1

/-- Sharpness counterexample: dropping `hH : IsInDM H` fails (`G = 1`, `H = 0`). -/
private theorem not_isInDM_iharaMul_zero_right :
    ¬ IsInDM (iharaMul (1 : DoubleShuffleSeries ℚ) 0) := fun h ↦ by
  have hnil := h.coeff_nil
  rw [one_iharaMul, WordPowerSeries.coeff_zero] at hnil
  exact zero_ne_one hnil

/-- Sharpness counterexample: dropping `hG : IsInDMZero G` fails (`G = 0`, `H = 1`). -/
private theorem not_isInDM_iharaMul_zero_left :
    ¬ IsInDM (iharaMul (0 : DoubleShuffleSeries ℚ) 1) := fun h ↦ by
  have hnil := h.coeff_nil
  rw [iharaMul_one, WordPowerSeries.coeff_zero] at hnil
  exact zero_ne_one hnil

/-! ### Section 1: $\mathsf{DM}_0$ Group Closure and Corollaries -/

/-- **Racinet's $\mathsf{DM}_0$ Group Closure Theorem** (G. Racinet, *Doubles mélanges des
polylogarithmes multiples aux racines de l'unité*, *Publ. Math. IHÉS* **95** (2002), 185–231,
DOI: `10.1007/s102400200004`, Theorem I and §3.2): for every commutative $\mathbb{Q}$-algebra $R$,
the double shuffle locus $\mathsf{DM}_0(R)$ is closed under the Ihara product $\circledast$ and
Ihara inversion $(-)^{\circledast -1}$. -/
@[megatheorem_corollary]
theorem isInDMZero_iharaMul_and_iharaInv.{u}
    (R : Type u) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R}
    (hG : IsInDMZero G) (hH : IsInDMZero H) :
    IsInDMZero (iharaMul G H) ∧ IsInDMZero (iharaInv G) :=
  let hL : IsInDMZero univLeftSeries := isInDMZero_univFormalMZVZeroSeries.mapAlgHom _
  let hR : IsInDMZero univRightSeries := isInDMZero_univFormalMZVZeroSeries.mapAlgHom _
  ⟨⟨PaperLib.MultipleZeta.isInDM_iharaMul_of_isInDMZero R hG hH.1, by
      rw [iharaMul_coeff_x_y_of_isInDMLambda hG hH, add_zero]⟩,
    PaperLib.MultipleZeta.isInDMZero_iharaInv_of_closed
      ⟨PaperLib.MultipleZeta.isInDM_iharaMul_of_isInDMZero _ hL hR.1, by
        rw [iharaMul_coeff_x_y_of_isInDMLambda hL hR, add_zero]⟩
      hG⟩

/-- Closure of `IsInDMZero` under the Ihara product $\circledast$ over every commutative
$\mathbb{Q}$-algebra `R`. -/
@[megatheorem_corollary]
theorem isInDMZero_iharaMul.{u}
    (R : Type u) [CommRing R] [Algebra ℚ R] {G H : DoubleShuffleSeries R}
    (hG : IsInDMZero G) (hH : IsInDMZero H) :
    IsInDMZero (iharaMul G H) :=
  (isInDMZero_iharaMul_and_iharaInv R hG hH).1

/-- Closure of `IsInDMZero` under Ihara inversion $(-)^{\circledast -1}$ over every commutative
$\mathbb{Q}$-algebra `R`. -/
@[megatheorem_corollary]
theorem isInDMZero_iharaInv.{u}
    (R : Type u) [CommRing R] [Algebra ℚ R] {G : DoubleShuffleSeries R}
    (hG : IsInDMZero G) :
    IsInDMZero (iharaInv G) :=
  (isInDMZero_iharaMul_and_iharaInv R hG hG).2

/-- Genuine Mathlib `Group` structure on `DoubleShuffleZeroSet R` under `iharaMul` and `iharaInv`,
for every commutative $\mathbb{Q}$-algebra `R`. -/
@[megatheorem_corollary, expose, reducible]
noncomputable def groupDoubleShuffleZeroSet.{u}
    (R : Type u) [CommRing R] [Algebra ℚ R] :
    Group (DoubleShuffleZeroSet R) :=
  groupDoubleShuffleZeroSetOfClosed (isInDMZero_iharaMul R) (isInDMZero_iharaInv R)

/-! ### Section 2: $\mathfrak{dm}_0$ Lie Algebra Closure and `dm0Lie` -/

/-- **Racinet's $\mathfrak{dm}_0$ Lie Subalgebra Theorem** (G. Racinet, *Doubles mélanges des
polylogarithmes multiples aux racines de l'unité*, *Publ. Math. IHÉS* **95** (2002), 185–231,
DOI: `10.1007/s102400200004`, Theorem II and §3.3): the linearized double shuffle space
$\mathfrak{dm}_0$ is closed under the Ihara Lie bracket. -/
@[megatheorem_corollary]
theorem dm0Submodule_lie_mem (f g : IharaLie)
    (hf : f ∈ dm0Submodule) (hg : g ∈ dm0Submodule) :
    ⁅f, g⁆ ∈ dm0Submodule :=
  PaperLib.MultipleZeta.dm0Submodule_lie_mem_of_closed
    (isInDMZero_iharaMul _
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _))
    (fun hG hH ↦ isInDMZero_iharaMul _ hG hH)
    hf hg

/-- Racinet's linearized double shuffle Lie subalgebra $\mathfrak{dm}_0 \le \mathrm{IharaLie}$. -/
@[megatheorem_corollary]
def dm0Lie : LieSubalgebra ℚ IharaLie :=
  dm0LieSubalgebra dm0Submodule_lie_mem

/-- Membership in `dm0Lie` is membership in `dm0Submodule`. -/
@[megatheorem_corollary, simp]
theorem mem_dm0Lie_iff (f : IharaLie) : f ∈ dm0Lie ↔ f ∈ dm0Submodule :=
  Iff.rfl

/-! ### Section 3: Splitting Theorem, Goncharov's Hopf Algebra, and Polynomiality -/

/-- **Racinet's Torsor Splitting and Graded Dual Theorem**: for any Lie subalgebra
$L \le \mathrm{IharaLie}$ with underlying $\mathbb{Q}$-submodule $\mathfrak{dm}_0$, there exists a
$\mathbb{Q}$-algebra isomorphism
$\mathcal{Z}^f \simeqₐ[\mathbb{Q}] \mathbb{Q}[X] \otimes_{\mathbb{Q}} \mathcal{U}(L)^\vee$
sending $\zeta^f(2)$ to $X \otimes 1$.

Derived from `PaperLib.MultipleZeta.isInDM_iharaMul_of_isInDMZero` via the Cartier–Milnor–Moore
isomorphism (`RacinetMilnorMoore`), the analytic real point in $\mathsf{DM}_1(\mathbb{R})$
(`RacinetAnalyticPoint`), and pro-unipotent descent to an even rational point and torsor
trivialization (`RacinetTorsorSplitting`). -/
@[megatheorem_corollary]
theorem exists_formalMZVAlgebra_algEquiv_polyTensorUEADual
    (L : LieSubalgebra ℚ IharaLie) (hL : L.toSubmodule = dm0Submodule) :
    ∃ e : FormalMZVAlgebra ≃ₐ[ℚ] TensorProduct ℚ (Polynomial ℚ) (GradedDualUEA L),
      e (zetaFormal [2]) = Polynomial.X ⊗ₜ[ℚ] 1 :=
  PaperLib.MultipleZeta.exists_formalMZVAlgebra_algEquiv_polyTensorUEADual_of_action
    (fun R _ _ _ _ hG hH ↦ PaperLib.MultipleZeta.isInDM_iharaMul_of_isInDMZero R hG hH) L hL

/-- Specialization of `exists_formalMZVAlgebra_algEquiv_polyTensorUEADual` to `dm0Lie`. -/
@[megatheorem_corollary]
theorem exists_formalMZVAlgebra_algEquiv_polyTensorDM0Dual :
    ∃ e : FormalMZVAlgebra ≃ₐ[ℚ] TensorProduct ℚ (Polynomial ℚ) (GradedDualUEA dm0Lie),
      e (zetaFormal [2]) = Polynomial.X ⊗ₜ[ℚ] 1 :=
  exists_formalMZVAlgebra_algEquiv_polyTensorUEADual dm0Lie rfl

/-- Goncharov's coproduct $\Delta : \mathcal{Z}^f_0 \toₐ[\mathbb{Q}]
\mathcal{Z}^f_0 \otimes_{\mathbb{Q}} \mathcal{Z}^f_0$. -/
@[megatheorem_corollary]
noncomputable def goncharovComul :
    FormalMZVZeroAlgebra →ₐ[ℚ] TensorProduct ℚ FormalMZVZeroAlgebra FormalMZVZeroAlgebra :=
  goncharovComulOfClosed
    (isInDMZero_iharaMul _
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _))

/-- Evaluation of `goncharovComul` on word generators of `FormalMZVZeroAlgebra`. -/
@[megatheorem_corollary, simp]
theorem goncharovComul_apply_quot_ofWord (w : List HoffmanLetter) :
    goncharovComul (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
      (iharaMul univLeftSeries univRightSeries).coeff w := by
  rw [goncharovComul]
  have h := congrArg (fun S : DoubleShuffleSeries _ ↦ S.coeff w)
    (dmZeroEquivAlgHom_symm_goncharovComulOfClosed
      (isInDMZero_iharaMul _
        (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
        (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)))
  rw [dmZeroEquivAlgHom_symm_apply_coe] at h
  exact h

/-- Goncharov's antipode $S : \mathcal{Z}^f_0 \toₐ[\mathbb{Q}] \mathcal{Z}^f_0$. -/
@[megatheorem_corollary]
noncomputable def goncharovAntipode : FormalMZVZeroAlgebra →ₐ[ℚ] FormalMZVZeroAlgebra :=
  goncharovAntipodeOfClosed
    (isInDMZero_iharaInv _ isInDMZero_univFormalMZVZeroSeries)

/-- Evaluation of `goncharovAntipode` on word generators of `FormalMZVZeroAlgebra`. -/
@[megatheorem_corollary, simp]
theorem goncharovAntipode_apply_quot_ofWord (w : List HoffmanLetter) :
    goncharovAntipode (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
      (iharaInv univFormalMZVZeroSeries).coeff w := by
  rw [goncharovAntipode]
  have h := congrArg (fun S : DoubleShuffleSeries _ ↦ S.coeff w)
    (dmZeroEquivAlgHom_symm_goncharovAntipodeOfClosed
      (isInDMZero_iharaInv _ isInDMZero_univFormalMZVZeroSeries))
  rw [dmZeroEquivAlgHom_symm_apply_coe] at h
  exact h

/-- Goncharov's `Coalgebra ℚ` structure on `FormalMZVZeroAlgebra`. -/
@[megatheorem_corollary, expose, reducible]
noncomputable def goncharovCoalgebra : Coalgebra ℚ FormalMZVZeroAlgebra :=
  goncharovCoalgebraOfClosed
    (isInDMZero_iharaMul _
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _))

/-- Goncharov's `Bialgebra ℚ` structure on `FormalMZVZeroAlgebra`. -/
@[megatheorem_corollary, expose, reducible]
noncomputable def goncharovBialgebra : Bialgebra ℚ FormalMZVZeroAlgebra :=
  goncharovBialgebraOfClosed
    (isInDMZero_iharaMul _
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _))

/-- Goncharov's `HopfAlgebra ℚ` structure on `FormalMZVZeroAlgebra`. -/
@[megatheorem_corollary, expose, reducible]
noncomputable def goncharovHopfAlgebra :
    let _ : Bialgebra ℚ FormalMZVZeroAlgebra := goncharovBialgebra
    HopfAlgebra ℚ FormalMZVZeroAlgebra :=
  goncharovHopfAlgebraOfClosed
    (isInDMZero_iharaMul _
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _))
    (isInDMZero_iharaInv _ isInDMZero_univFormalMZVZeroSeries)

/-- Weight-grading compatibility of Goncharov's coproduct `goncharovComul`. -/
@[megatheorem_corollary]
theorem goncharovComul_mem_tensorWeight {n : ℕ} {x : FormalMZVZeroAlgebra}
    (hx : x ∈ formalMZVZeroWeight n) :
    goncharovComul x ∈ formalMZVZeroTensorWeight n :=
  goncharovComulOfClosed_mem_tensorWeight
    (isInDMZero_iharaMul _
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _)
      (isInDMZero_univFormalMZVZeroSeries.mapAlgHom _))
    hx

/-- The formal multiple zeta value algebra $\mathcal{Z}^f$ is isomorphic as a $\mathbb{Q}$-algebra
to a multivariate polynomial algebra `MvPolynomial (Option (LieHomogeneousBasisIdx dm0Lie)) ℚ`. -/
@[megatheorem_corollary]
theorem exists_formalMZVAlgebra_algEquiv_mvPolynomial :
    Nonempty
      (FormalMZVAlgebra ≃ₐ[ℚ] MvPolynomial (Option (LieHomogeneousBasisIdx dm0Lie)) ℚ) := by
  rcases exists_formalMZVAlgebra_algEquiv_polyTensorDM0Dual with ⟨e, _⟩
  let e1 : TensorProduct ℚ (Polynomial ℚ) (GradedDualUEA dm0Lie) ≃ₐ[ℚ]
      TensorProduct ℚ (Polynomial ℚ) (MvPolynomial (LieHomogeneousBasisIdx dm0Lie) ℚ) :=
    Algebra.TensorProduct.congr AlgEquiv.refl (gradedDualUEAMvPolyEquiv dm0Lie)
  let e2 : TensorProduct ℚ (Polynomial ℚ) (MvPolynomial (LieHomogeneousBasisIdx dm0Lie) ℚ) ≃ₐ[ℚ]
      TensorProduct ℚ (MvPolynomial (LieHomogeneousBasisIdx dm0Lie) ℚ) (Polynomial ℚ) :=
    Algebra.TensorProduct.comm ℚ (Polynomial ℚ) (MvPolynomial (LieHomogeneousBasisIdx dm0Lie) ℚ)
  let e3 : TensorProduct ℚ (MvPolynomial (LieHomogeneousBasisIdx dm0Lie) ℚ) (Polynomial ℚ) ≃ₐ[ℚ]
      Polynomial (MvPolynomial (LieHomogeneousBasisIdx dm0Lie) ℚ) :=
    (polyEquivTensor ℚ (MvPolynomial (LieHomogeneousBasisIdx dm0Lie) ℚ)).symm
  let e4 : Polynomial (MvPolynomial (LieHomogeneousBasisIdx dm0Lie) ℚ) ≃ₐ[ℚ]
      MvPolynomial (Option (LieHomogeneousBasisIdx dm0Lie)) ℚ :=
    (MvPolynomial.optionEquivLeft ℚ (LieHomogeneousBasisIdx dm0Lie)).symm
  exact ⟨e.trans (e1.trans (e2.trans (e3.trans e4)))⟩

/-- Nonemptiness of Racinet's $\mu$-parameterized double shuffle set $\mathsf{DM}_\mu(R)$ for
every commutative $\mathbb{Q}$-algebra `R` and every `μ : R`. -/
@[megatheorem_corollary]
theorem nonempty_doubleShuffleLambdaSet.{u}
    (R : Type u) [CommRing R] [Algebra ℚ R] (μ : R) :
    Nonempty (DoubleShuffleLambdaSet R μ) := by
  rcases exists_formalMZVAlgebra_algEquiv_polyTensorDM0Dual with ⟨e, he⟩
  exact nonempty_doubleShuffleLambdaSet_of_algEquiv e he R μ

/-! ### Section 4: Unconditional Base Cases, Nontrivial Witnesses, and Sharpness -/

section CompanionWitnesses

/-- Explicit nonzero weight-$3$ element of $\mathfrak{dm}_0$, realizing the Lie polynomial
$[x, [x, y]] - [y, [x, y]] = x^2 y - 2 x y x + y x^2 + x y^2 - 2 y x y + y^2 x$. -/
@[expose] def dm0GenThree : IharaLie where
  val :=
    ⟨fun w ↦
      match w with
      | [.x, .x, .y] => 1
      | [.x, .y, .x] => -2
      | [.y, .x, .x] => 1
      | [.x, .y, .y] => 1
      | [.y, .x, .y] => -2
      | [.y, .y, .x] => 1
      | _ => 0⟩
  coeff_nil := rfl

private lemma dm0GenThree_coeff_eq_zero_of_length_ne_three {w : List HoffmanLetter}
    (hw : w.length ≠ 3) : dm0GenThree.val.coeff w = 0 := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> cases b <;> rfl
  · simp at hw
  · cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma dm0GenThree_isShufflePrimitive : IsShufflePrimitive dm0GenThree.val := by
  intro u v hu hv
  rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
  by_cases hlen : u.length + v.length = 3
  · have hu1 : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    have hv1 : 1 ≤ v.length := List.length_pos_of_ne_nil hv
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
    · exact absurd rfl hu
    · rcases v with _ | ⟨a', _ | ⟨b', _ | ⟨c', r'⟩⟩⟩
      · exact absurd rfl hv
      · simp at hlen
      · cases a <;> cases a' <;> cases b' <;>
          norm_num [shufflePairing_ofWord, listShuffle_cons_cons, listShuffle_nil_left,
            listShuffle_nil_right, dm0GenThree]
      · simp only [List.length_cons] at hlen; omega
    · rcases v with _ | ⟨a', _ | ⟨b', r'⟩⟩
      · exact absurd rfl hv
      · cases a <;> cases b <;> cases a' <;>
          norm_num [shufflePairing_ofWord, listShuffle_cons_cons, listShuffle_nil_left,
            listShuffle_nil_right, dm0GenThree]
      · simp only [List.length_cons] at hlen; omega
    · simp only [List.length_cons] at hlen; omega
  · rw [List.sum_eq_zero]
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
    simp only [shufflePairing_ofWord]
    exact dm0GenThree_coeff_eq_zero_of_length_ne_three ((length_mem_listShuffle hw).symm ▸ hlen)

private lemma projY_add_linCorr_dm0GenThree_coeff_eq_zero {u : List ℕ+}
    (hu : wordWeightY u ≠ 3) :
    (projY dm0GenThree.val + linCorr dm0GenThree.val).coeff u = 0 := by
  rw [WordPowerSeries.coeff_add, coeff_projY, coeff_linCorr, coeff_corrLogSeries]
  have h1 : dm0GenThree.val.coeff (wordYToX u) = 0 :=
    dm0GenThree_coeff_eq_zero_of_length_ne_three (by simpa [length_wordYToX] using hu)
  rw [h1, zero_add]
  split_ifs with hrep
  · have hwt : u.length = wordWeightY u := by
      conv_rhs => rw [hrep.1]
      simp [wordWeightY_replicate]
    have hneq : u.length ≠ 3 := hwt ▸ hu
    have hpos : 0 < u.length := lt_of_lt_of_le (by decide) hrep.2
    have hcoeff : (projY dm0GenThree.val).coeff [Nat.toPNat' u.length] = 0 := by
      rw [coeff_projY]
      refine dm0GenThree_coeff_eq_zero_of_length_ne_three ?_
      rw [length_wordYToX, wordWeightY_cons, wordWeightY_nil, add_zero, Nat.toPNat'_coe]
      simpa [hpos] using hneq
    rw [hcoeff, smul_zero]
  · rfl

private lemma dm0GenThree_isStufflePrimitive :
    IsStufflePrimitive (projY dm0GenThree.val + linCorr dm0GenThree.val) := by
  intro u v hu hv
  rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
  by_cases hwt : wordWeightY u + wordWeightY v = 3
  · have hpos : ∀ l : List ℕ+, l.length ≤ wordWeightY l := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, wordWeightY_cons]
        have := a.pos
        omega
    have hu_le : u.length ≤ wordWeightY u := hpos u
    have hv_le : v.length ≤ wordWeightY v := hpos v
    have hu_wt : 1 ≤ wordWeightY u := Nat.le_trans (List.length_pos_of_ne_nil hu) hu_le
    have hv_wt : 1 ≤ wordWeightY v := Nat.le_trans (List.length_pos_of_ne_nil hv) hv_le
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
    · exact absurd rfl hu
    · rcases v with _ | ⟨a', _ | ⟨b', _ | ⟨c', r'⟩⟩⟩
      · exact absurd rfl hv
      · simp only [wordWeightY_cons, wordWeightY_nil, add_zero] at hwt
        have ha_pos : 1 ≤ a.val := a.pos
        have ha'_pos : 1 ≤ a'.val := a'.pos
        have ha : a.val = 1 ∨ a.val = 2 := by omega
        rcases ha with ha1 | ha2
        · have ha' : a' = 2 := Subtype.ext (by change a'.val = 2; omega)
          have ha_eq : a = 1 := Subtype.ext (by change a.val = 1; exact ha1)
          subst ha_eq; subst ha'
          norm_num [stufflePairing_ofWord, indexStuffle_cons_cons, indexStuffle_nil_left,
            indexStuffle_nil_right, WordPowerSeries.coeff_add, coeff_projY, coeff_linCorr,
            coeff_corrLogSeries, dm0GenThree, wordYToX_cons, wordYToX_nil]
        · have ha' : a' = 1 := Subtype.ext (by change a'.val = 1; omega)
          have ha_eq : a = 2 := Subtype.ext (by change a.val = 2; exact ha2)
          subst ha_eq; subst ha'
          norm_num [stufflePairing_ofWord, indexStuffle_cons_cons, indexStuffle_nil_left,
            indexStuffle_nil_right, WordPowerSeries.coeff_add, coeff_projY, coeff_linCorr,
            coeff_corrLogSeries, dm0GenThree, wordYToX_cons, wordYToX_nil]
      · simp only [wordWeightY_cons, wordWeightY_nil, add_zero] at hwt
        have ha_pos : 1 ≤ a.val := a.pos
        have ha'_pos : 1 ≤ a'.val := a'.pos
        have hb'_pos : 1 ≤ b'.val := b'.pos
        have ha_eq : a = 1 := Subtype.ext (by change a.val = 1; omega)
        have ha'_eq : a' = 1 := Subtype.ext (by change a'.val = 1; omega)
        have hb'_eq : b' = 1 := Subtype.ext (by change b'.val = 1; omega)
        subst ha_eq; subst ha'_eq; subst hb'_eq
        norm_num [stufflePairing_ofWord, indexStuffle_cons_cons, indexStuffle_nil_left,
          indexStuffle_nil_right, WordPowerSeries.coeff_add, coeff_projY, coeff_linCorr,
          coeff_corrLogSeries, dm0GenThree, wordYToX_cons, wordYToX_nil]
      · simp only [List.length_cons] at hv_le; omega
    · rcases v with _ | ⟨a', _ | ⟨b', r'⟩⟩
      · exact absurd rfl hv
      · simp only [wordWeightY_cons, wordWeightY_nil, add_zero] at hwt
        have ha_pos : 1 ≤ a.val := a.pos
        have hb_pos : 1 ≤ b.val := b.pos
        have ha'_pos : 1 ≤ a'.val := a'.pos
        have ha_eq : a = 1 := Subtype.ext (by change a.val = 1; omega)
        have hb_eq : b = 1 := Subtype.ext (by change b.val = 1; omega)
        have ha'_eq : a' = 1 := Subtype.ext (by change a'.val = 1; omega)
        subst ha_eq; subst hb_eq; subst ha'_eq
        norm_num [stufflePairing_ofWord, indexStuffle_cons_cons, indexStuffle_nil_left,
          indexStuffle_nil_right, WordPowerSeries.coeff_add, coeff_projY, coeff_linCorr,
          coeff_corrLogSeries, dm0GenThree, wordYToX_cons, wordYToX_nil]
      · simp only [List.length_cons] at hu_le hv_le; omega
    · simp only [List.length_cons] at hu_le; omega
  · rw [List.sum_eq_zero]
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
    simp only [stufflePairing_ofWord]
    exact projY_add_linCorr_dm0GenThree_coeff_eq_zero ((wordWeightY_mem_indexStuffle hw).symm ▸ hwt)

/-- **Unconditional Base Case 1**: for every commutative $\mathbb{Q}$-algebra `R` and every
`G ∈ DM_0(R)`, the identity series `1` and left/right Ihara products `1 ⊛ G`, `G ⊛ 1`, and
`iharaInv 1` all belong unconditionally to `IsInDMZero` under standard Lean axioms. -/
theorem isInDMZero_iharaMul_base (R : Type*) [CommRing R] [Algebra ℚ R]
    {G : DoubleShuffleSeries R} (hG : IsInDMZero G) :
    IsInDMZero (1 : DoubleShuffleSeries R) ∧
      IsInDMZero (iharaMul 1 G) ∧ IsInDMZero (iharaMul G 1) ∧
      IsInDMZero (iharaInv (1 : DoubleShuffleSeries R)) :=
  ⟨isInDMZero_one, by simpa only [one_iharaMul] using hG,
    by simpa only [iharaMul_one] using hG, (iharaMul_one_mem_dmZero R).2⟩

/-- **Nontrivial $\mathfrak{dm}_0$ Witness Specification**: `dm0GenThree` is nonzero, lies in
`dm0Submodule` and `dm0Weight 3`, and satisfies self-bracket closure unconditionally under standard
Lean axioms (proving in particular `dm0Submodule ≠ ⊥`). -/
theorem dm0GenThree_spec :
    dm0GenThree ≠ 0 ∧ dm0GenThree ∈ dm0Submodule ∧ dm0GenThree ∈ dm0Weight 3 ∧
      ⁅dm0GenThree, dm0GenThree⁆ ∈ dm0Submodule := by
  have hne : dm0GenThree ≠ 0 := fun h ↦ by
    have hcoeff : dm0GenThree.val.coeff [.x, .x, .y] = 0 := by rw [h]; rfl
    norm_num [dm0GenThree] at hcoeff
  have hmem : dm0GenThree ∈ dm0Submodule :=
    ⟨rfl, rfl, rfl, dm0GenThree_isShufflePrimitive, dm0GenThree_isStufflePrimitive⟩
  have hwt : dm0GenThree ∈ dm0Weight 3 :=
    ⟨hmem, fun w hw ↦ dm0GenThree_coeff_eq_zero_of_length_ne_three hw⟩
  have hlie : ⁅dm0GenThree, dm0GenThree⁆ ∈ dm0Submodule := by
    rw [lie_self]
    exact dm0Submodule.zero_mem
  exact ⟨hne, hmem, hwt, hlie⟩

/-- **Unconditional Base Case 2**: whenever `f ∈ dm0Weight m` and `g ∈ dm0Weight n` with `m ≤ 2`
or `n ≤ 2`, their Ihara Lie bracket satisfies `⁅f, g⁆ ∈ dm0Submodule` unconditionally under
standard Lean axioms. -/
theorem dm0Submodule_lie_mem_of_le_two {m n : ℕ} {f g : IharaLie}
    (hmn : m ≤ 2 ∨ n ≤ 2) (hf : f ∈ dm0Weight m) (hg : g ∈ dm0Weight n) :
    ⁅f, g⁆ ∈ dm0Submodule := by
  rcases hmn with hm | hn
  · have hf0 : f = 0 := by
      rw [← Submodule.mem_bot (R := ℚ), ← dm0Weight_le_two_eq_bot hm]
      exact hf
    subst hf0; rw [zero_lie]; exact dm0Submodule.zero_mem
  · have hg0 : g = 0 := by
      rw [← Submodule.mem_bot (R := ℚ), ← dm0Weight_le_two_eq_bot hn]
      exact hg
    subst hg0; rw [lie_zero]; exact dm0Submodule.zero_mem

private noncomputable def dm2Series : DoubleShuffleSeries ℚ :=
  WordPowerSeries.ofWord [.x, .y] - WordPowerSeries.ofWord [.y, .x]

private lemma dm2Series_coeff_eq_zero_of_length_ne_two {w : List HoffmanLetter}
    (hw : w.length ≠ 2) : dm2Series.coeff w = 0 := by
  by_cases h1 : w = [.x, .y]
  · simp [h1] at hw
  · by_cases h2 : w = [.y, .x]
    · simp [h2] at hw
    · simp [dm2Series, h1, h2]

private lemma dm2Series_isShufflePrimitive : IsShufflePrimitive dm2Series := by
  intro u v hu hv
  rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
  by_cases hlen : u.length + v.length = 2
  · have hu1 : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    have hv1 : 1 ≤ v.length := List.length_pos_of_ne_nil hv
    rcases u with _ | ⟨a, _ | ⟨b, r⟩⟩
    · exact absurd rfl hu
    · rcases v with _ | ⟨a', _ | ⟨b', r'⟩⟩
      · exact absurd rfl hv
      · cases a <;> cases a' <;>
          simp [dm2Series, shufflePairing_ofWord, listShuffle_cons_cons, listShuffle_nil_left,
            listShuffle_nil_right]
      · simp only [List.length_cons] at hlen; omega
    · simp only [List.length_cons] at hlen; omega
  · rw [List.sum_eq_zero]
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
    simp only [shufflePairing_ofWord]
    exact dm2Series_coeff_eq_zero_of_length_ne_two ((length_mem_listShuffle hw).symm ▸ hlen)

private lemma projY_add_linCorr_dm2Series_coeff_eq_zero {u : List ℕ+}
    (hu : wordWeightY u ≠ 2) :
    (projY dm2Series + linCorr dm2Series).coeff u = 0 := by
  rw [WordPowerSeries.coeff_add, coeff_projY, coeff_linCorr, coeff_corrLogSeries]
  have h1 : dm2Series.coeff (wordYToX u) = 0 :=
    dm2Series_coeff_eq_zero_of_length_ne_two (by simpa [length_wordYToX] using hu)
  rw [h1, zero_add]
  split_ifs with hrep
  · have hwt : u.length = wordWeightY u := by
      conv_rhs => rw [hrep.1]
      simp [wordWeightY_replicate]
    have hneq : u.length ≠ 2 := hwt ▸ hu
    have hpos : 0 < u.length := lt_of_lt_of_le (by decide) hrep.2
    have hcoeff : (projY dm2Series).coeff [Nat.toPNat' u.length] = 0 := by
      rw [coeff_projY]
      refine dm2Series_coeff_eq_zero_of_length_ne_two ?_
      rw [length_wordYToX, wordWeightY_cons, wordWeightY_nil, add_zero, Nat.toPNat'_coe]
      simpa [hpos] using hneq
    rw [hcoeff, smul_zero]
  · rfl

private lemma dm2Series_isStufflePrimitive :
    IsStufflePrimitive (projY dm2Series + linCorr dm2Series) := by
  intro u v hu hv
  rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
  by_cases hwt : wordWeightY u + wordWeightY v = 2
  · have hpos : ∀ l : List ℕ+, l.length ≤ wordWeightY l := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, wordWeightY_cons]
        have := a.pos
        omega
    have hu_le : u.length ≤ wordWeightY u := hpos u
    have hv_le : v.length ≤ wordWeightY v := hpos v
    have hu_wt : 1 ≤ wordWeightY u := Nat.le_trans (List.length_pos_of_ne_nil hu) hu_le
    have hv_wt : 1 ≤ wordWeightY v := Nat.le_trans (List.length_pos_of_ne_nil hv) hv_le
    rcases u with _ | ⟨a, _ | ⟨b, r⟩⟩
    · exact absurd rfl hu
    · rcases v with _ | ⟨a', _ | ⟨b', r'⟩⟩
      · exact absurd rfl hv
      · simp only [wordWeightY_cons, wordWeightY_nil, add_zero] at hwt
        have ha_pos : 1 ≤ a.val := a.pos
        have ha'_pos : 1 ≤ a'.val := a'.pos
        have ha_eq : a = 1 := Subtype.ext (by change a.val = 1; omega)
        have ha'_eq : a' = 1 := Subtype.ext (by change a'.val = 1; omega)
        subst ha_eq; subst ha'_eq
        norm_num [stufflePairing_ofWord, indexStuffle_cons_cons, indexStuffle_nil_left,
          indexStuffle_nil_right, WordPowerSeries.coeff_add, coeff_projY, coeff_linCorr,
          coeff_corrLogSeries, dm2Series, wordYToX_cons, wordYToX_nil]
      · simp only [List.length_cons] at hv_le; omega
    · simp only [List.length_cons] at hu_le; omega
  · rw [List.sum_eq_zero]
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
    simp only [stufflePairing_ofWord]
    exact projY_add_linCorr_dm2Series_coeff_eq_zero ((wordWeightY_mem_indexStuffle hw).symm ▸ hwt)

private lemma list_map_sum_eq_sum_add {R : Type*} [AddCommMonoid R] {α : Type*}
    (l : List α) (f g : α → R) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, add_assoc, add_left_comm]

private lemma smul_list_sum {R : Type*} [Semiring R] (c : R) (l : List R) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

private lemma isInDM_one_add_inr_smul {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module ℚᵐᵒᵖ M] [IsCentralScalar ℚ M] (v₁ v₂ : M) (f₁ f₂ : DoubleShuffleSeries ℚ)
    (h1_nil : f₁.coeff [] = 0) (h1_x : f₁.coeff [.x] = 0) (h1_y : f₁.coeff [.y] = 0)
    (h1_sh : IsShufflePrimitive f₁) (h1_st : IsStufflePrimitive (projY f₁ + linCorr f₁))
    (h2_nil : f₂.coeff [] = 0) (h2_x : f₂.coeff [.x] = 0) (h2_y : f₂.coeff [.y] = 0)
    (h2_sh : IsShufflePrimitive f₂) (h2_st : IsStufflePrimitive (projY f₂ + linCorr f₂)) :
    let R := TrivSqZeroExt ℚ M
    let ι : ℚ →ₐ[ℚ] R := Algebra.ofId ℚ R
    let φ : DoubleShuffleSeries R :=
      1 + (TrivSqZeroExt.inr v₁ : R) • WordPowerSeries.mapAlgHom ι f₁ +
        (TrivSqZeroExt.inr v₂ : R) • WordPowerSeries.mapAlgHom ι f₂
    IsInDM φ := by
  intro R ι φ
  have hmul_zero : ∀ u v : M,
      (TrivSqZeroExt.inr u : R) * (TrivSqZeroExt.inr v : R) = 0 := fun u v ↦
    TrivSqZeroExt.inr_mul_inr ℚ u v
  have hmap_inr : ∀ (v : M) (q : ℚ),
      (TrivSqZeroExt.inr v : R) * ι q = TrivSqZeroExt.inr (q • v) := by
    intro v q
    ext
    · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul, TrivSqZeroExt.fst_inr]
    · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_smul, zero_add]
      change MulOpposite.op q • v = q • v
      rw [op_smul_eq_smul]
  have hcoeff_inr : ∀ (w : List HoffmanLetter),
      w ≠ [] → ∃ m : M, φ.coeff w = TrivSqZeroExt.inr m := by
    intro w hw
    refine ⟨f₁.coeff w • v₁ + f₂.coeff w • v₂, ?_⟩
    simp only [φ, WordPowerSeries.coeff_add, WordPowerSeries.coeff_one_of_ne_nil hw, zero_add,
      WordPowerSeries.coeff_smul, smul_eq_mul, WordPowerSeries.coeff_mapAlgHom, hmap_inr]
    rw [← TrivSqZeroExt.inr_add]
  have hφ_nil : φ.coeff [] = 1 := by
    simp only [φ, WordPowerSeries.coeff_add, WordPowerSeries.coeff_one_nil,
      WordPowerSeries.coeff_smul, smul_eq_mul, WordPowerSeries.coeff_mapAlgHom, h1_nil, h2_nil,
      map_zero, mul_zero, add_zero]
  have hφ_x : φ.coeff [.x] = 0 := by
    simp [φ, h1_x, h2_x]
  have hφ_y : φ.coeff [.y] = 0 := by
    simp [φ, h1_y, h2_y]
  have hsh : IsShuffleGrouplike φ := by
    refine ⟨hφ_nil, fun u v ↦ ?_⟩
    by_cases hu : u = []
    · subst hu; simp [hφ_nil, ShuffleAlgebra.ofWord_nil]
    · by_cases hv : v = []
      · subst hv; simp [hφ_nil, ShuffleAlgebra.ofWord_nil]
      · rcases hcoeff_inr u hu with ⟨mu, hmu⟩
        rcases hcoeff_inr v hv with ⟨mv, hmv⟩
        rw [hmu, hmv, hmul_zero, ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
        have hlen_u : 1 ≤ u.length := List.length_pos_of_ne_nil hu
        have hlen_v : 1 ≤ v.length := List.length_pos_of_ne_nil hv
        have hterm : ((listShuffle u v).map fun y ↦
            shufflePairing φ (ShuffleAlgebra.ofWord y)).sum =
            ((listShuffle u v).map fun y ↦
              (TrivSqZeroExt.inr v₁ : R) * ι (f₁.coeff y) +
                (TrivSqZeroExt.inr v₂ : R) * ι (f₂.coeff y)).sum := by
          congr 1
          refine List.map_congr_left fun w hw ↦ ?_
          have hlen := length_mem_listShuffle hw
          have hwne : w ≠ [] := by intro h0; simp [h0] at hlen; omega
          simp [φ, shufflePairing_ofWord, hwne]
        rw [List.map_map, show ((⇑(shufflePairing φ)) ∘ ShuffleAlgebra.ofWord) =
            (fun y ↦ shufflePairing φ (ShuffleAlgebra.ofWord y)) from rfl,
          hterm, list_map_sum_eq_sum_add]
        have hpair : ∀ (v0 : M) (f0 : DoubleShuffleSeries ℚ),
            ((listShuffle u v).map fun y ↦ (TrivSqZeroExt.inr v0 : R) * ι (f0.coeff y)).sum =
              (TrivSqZeroExt.inr v0 : R) *
                ι (shufflePairing f0 (ShuffleAlgebra.ofWord u * ShuffleAlgebra.ofWord v)) := by
          intro v0 f0
          rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum, map_list_sum, smul_list_sum]
          simp [List.map_map, Function.comp_def, shufflePairing_ofWord]
        rw [hpair v₁ f₁, hpair v₂ f₂, h1_sh u v hu hv, h2_sh u v hu hv, map_zero, mul_zero,
          mul_zero, add_zero]
  have hprojY : ∀ w : List ℕ+, w ≠ [] →
      (projY φ).coeff w = (TrivSqZeroExt.inr v₁ : R) * ι ((projY f₁).coeff w) +
        (TrivSqZeroExt.inr v₂ : R) * ι ((projY f₂).coeff w) := by
    intro w hw
    simp [φ, coeff_projY, hw]
  have hcorrLog : ∀ w : List ℕ+,
      (corrLogSeries φ).coeff w = (TrivSqZeroExt.inr v₁ : R) * ι ((linCorr f₁).coeff w) +
        (TrivSqZeroExt.inr v₂ : R) * ι ((linCorr f₂).coeff w) := by
    intro w
    simp only [coeff_corrLogSeries, coeff_linCorr]
    split_ifs with h
    · have hne : [Nat.toPNat' w.length] ≠ [] := List.cons_ne_nil _ _
      have hsmul_inr : ∀ (q : ℚ) (m : M),
          q • (TrivSqZeroExt.inr m : R) = TrivSqZeroExt.inr (q • m) := fun q m ↦ by
        ext
        · simp [TrivSqZeroExt.fst_smul]
        · simp [TrivSqZeroExt.snd_smul]
      rw [hprojY _ hne, hmap_inr, hmap_inr, smul_add, hsmul_inr, hsmul_inr, hmap_inr, hmap_inr,
        smul_smul, smul_smul]
      simp only [smul_eq_mul]
    · simp only [map_zero, mul_zero, add_zero]
  have hcorr_fst : ∀ w : List ℕ+, ((corrLogSeries φ).coeff w).fst = 0 := by
    intro w
    rw [hcorrLog w, TrivSqZeroExt.fst_add, hmap_inr, hmap_inr, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.fst_inr, add_zero]
  have hcorr_sq : corrLogSeries φ * corrLogSeries φ = 0 := by
    refine WordPowerSeries.ext fun w ↦ ?_
    rw [WordPowerSeries.coeff_mul, WordPowerSeries.coeff_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : ∀ x y : R, x.fst = 0 → y.fst = 0 → x * y = 0 := fun x y hx hy ↦ by
      ext
      · rw [TrivSqZeroExt.fst_mul, hx, zero_mul, TrivSqZeroExt.fst_zero]
      · rw [TrivSqZeroExt.snd_mul, hx, hy, zero_smul, MulOpposite.op_zero, zero_smul, add_zero,
          TrivSqZeroExt.snd_zero]
    exact this _ _ (hcorr_fst _) (hcorr_fst _)
  have hcorr_pow : ∀ n : ℕ, 2 ≤ n → corrLogSeries φ ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, pow_two, hcorr_sq, mul_zero]
  have hcorrFactor : corrFactor φ = 1 + corrLogSeries φ := by
    rw [corrFactor_def]
    refine WordPowerSeries.ext fun w ↦ ?_
    rw [WordPowerSeries.coeff_expSeries, WordPowerSeries.coeff_add]
    rcases w with _ | ⟨a, rest⟩
    · have hnil : ∀ f : DoubleShuffleSeries ℚ, (linCorr f).coeff [] = 0 := fun f ↦ by
        rw [coeff_linCorr, coeff_corrLogSeries]; simp
      simp [hcorrLog, hnil]
    · simp only [List.length_cons]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : (∑ x ∈ Finset.range rest.length,
          ((x + 1 + 1).factorial : ℚ)⁻¹ •
            (corrLogSeries φ ^ (x + 1 + 1)).coeff (a :: rest)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [hcorr_pow (k + 1 + 1) (by omega), WordPowerSeries.coeff_zero, smul_zero]
      rw [hrest]
      simp [WordPowerSeries.coeff_one, add_comm]
  have hprojY_fst : ∀ w : List ℕ+, (projY φ - 1).coeff w =
      (TrivSqZeroExt.inr v₁ : R) * ι ((projY f₁).coeff w) +
        (TrivSqZeroExt.inr v₂ : R) * ι ((projY f₂).coeff w) := by
    intro w
    by_cases hw : w = []
    · subst hw
      have h1 : (projY f₁).coeff [] = 0 := by simpa [coeff_projY] using h1_nil
      have h2 : (projY f₂).coeff [] = 0 := by simpa [coeff_projY] using h2_nil
      simp [φ, coeff_projY, h1_nil, h2_nil, h1, h2]
    · simp [WordPowerSeries.coeff_sub, hprojY w hw, hw]
  have hmul_tail_zero : corrLogSeries φ * (projY φ - 1) = 0 := by
    refine WordPowerSeries.ext fun w ↦ ?_
    rw [WordPowerSeries.coeff_mul, WordPowerSeries.coeff_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hc : ((corrLogSeries φ).coeff (w.take i)).fst = 0 := hcorr_fst _
    have hy : ((projY φ - 1).coeff (w.drop i)).fst = 0 := by
      rw [hprojY_fst, TrivSqZeroExt.fst_add, hmap_inr, hmap_inr, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.fst_inr, add_zero]
    have hmul : ∀ x y : R, x.fst = 0 → y.fst = 0 → x * y = 0 := fun x y hx hy ↦ by
      ext
      · rw [TrivSqZeroExt.fst_mul, hx, zero_mul, TrivSqZeroExt.fst_zero]
      · rw [TrivSqZeroExt.snd_mul, hx, hy, zero_smul, MulOpposite.op_zero, zero_smul, add_zero,
          TrivSqZeroExt.snd_zero]
    exact hmul _ _ hc hy
  have hphiStar : ∀ w : List ℕ+, w ≠ [] →
      (phiStar φ).coeff w = (TrivSqZeroExt.inr v₁ : R) * ι ((projY f₁ + linCorr f₁).coeff w) +
        (TrivSqZeroExt.inr v₂ : R) * ι ((projY f₂ + linCorr f₂).coeff w) := by
    intro w hw
    have hmul : phiStar φ = 1 + (projY φ - 1) + corrLogSeries φ := by
      rw [phiStar_def, hcorrFactor]
      calc (1 + corrLogSeries φ) * projY φ
          = (1 + corrLogSeries φ) * (1 + (projY φ - 1)) := by
              rw [add_sub_cancel]
        _ = 1 + (projY φ - 1) + corrLogSeries φ + corrLogSeries φ * (projY φ - 1) := by
              simp only [add_mul, mul_add, one_mul, mul_one, ← add_assoc]
              rw [add_right_comm 1 (corrLogSeries φ)]
        _ = 1 + (projY φ - 1) + corrLogSeries φ := by rw [hmul_tail_zero, add_zero]
    rw [hmul, WordPowerSeries.coeff_add, WordPowerSeries.coeff_add,
      WordPowerSeries.coeff_one_of_ne_nil hw, zero_add, hprojY_fst w, hcorrLog w]
    simp only [WordPowerSeries.coeff_add, map_add, mul_add]
    abel
  have hphi_nil : (phiStar φ).coeff [] = 1 := by simp [phiStar_coeff_nil, hφ_nil]
  have hphi_inr : ∀ w : List ℕ+, w ≠ [] → ∃ m : M, (phiStar φ).coeff w = TrivSqZeroExt.inr m := by
    intro w hw
    rw [hphiStar w hw, hmap_inr, hmap_inr, ← TrivSqZeroExt.inr_add]
    exact ⟨((projY f₁ + linCorr f₁).coeff w) • v₁ + ((projY f₂ + linCorr f₂).coeff w) • v₂, rfl⟩
  have hst : IsStuffleGrouplike (phiStar φ) := by
    refine ⟨hphi_nil, fun u v ↦ ?_⟩
    by_cases hu : u = []
    · subst hu; simp [hphi_nil, StuffleAlgebra.ofWord_nil]
    · by_cases hv : v = []
      · subst hv; simp [hphi_nil, StuffleAlgebra.ofWord_nil]
      · rcases hphi_inr u hu with ⟨mu, hmu⟩
        rcases hphi_inr v hv with ⟨mv, hmv⟩
        rw [hmu, hmv, hmul_zero, StuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
        have hterm : ((indexStuffle u v).map fun y ↦
            stufflePairing (phiStar φ) (StuffleAlgebra.ofWord y)).sum =
            ((indexStuffle u v).map fun y ↦
              (TrivSqZeroExt.inr v₁ : R) * ι ((projY f₁ + linCorr f₁).coeff y) +
                (TrivSqZeroExt.inr v₂ : R) * ι ((projY f₂ + linCorr f₂).coeff y)).sum := by
          congr 1
          refine List.map_congr_left fun w hw ↦ ?_
          have hwt := wordWeightY_mem_indexStuffle hw
          have hwne : w ≠ [] := by
            intro h0; rw [h0, wordWeightY_nil] at hwt
            cases u with
            | nil => exact hu rfl
            | cons a _ =>
              simp only [wordWeightY_cons] at hwt; have := a.pos; omega
          simp [stufflePairing_ofWord, hphiStar w hwne]
        rw [List.map_map, show ((⇑(stufflePairing (phiStar φ))) ∘ StuffleAlgebra.ofWord) =
            (fun y ↦ stufflePairing (phiStar φ) (StuffleAlgebra.ofWord y)) from rfl,
          hterm, list_map_sum_eq_sum_add]
        have hpair : ∀ (v0 : M) (ψ0 : WordPowerSeries ℕ+ ℚ),
            ((indexStuffle u v).map fun y ↦ (TrivSqZeroExt.inr v0 : R) * ι (ψ0.coeff y)).sum =
              (TrivSqZeroExt.inr v0 : R) *
                ι (stufflePairing ψ0 (StuffleAlgebra.ofWord u * StuffleAlgebra.ofWord v)) := by
          intro v0 ψ0
          rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum, map_list_sum, smul_list_sum]
          simp [List.map_map, Function.comp_def, stufflePairing_ofWord]
        rw [hpair v₁ _, hpair v₂ _, h1_st u v hu hv, h2_st u v hu hv, map_zero, mul_zero,
          mul_zero, add_zero]
  exact ⟨hφ_x, hφ_y, hsh, hst⟩

private lemma kappaSeries_inr_eq_self (f g : DoubleShuffleSeries ℚ) :
    let R := TrivSqZeroExt ℚ ℚ
    let ι : ℚ →ₐ[ℚ] R := Algebra.ofId ℚ R
    let ε : R := TrivSqZeroExt.inr 1
    let φ : DoubleShuffleSeries R := 1 + ε • WordPowerSeries.mapAlgHom ι f
    let ψ : DoubleShuffleSeries R := ε • WordPowerSeries.mapAlgHom ι g
    kappaSeries φ ψ = ψ := by
  intro R ι ε φ ψ
  let fstH : R →ₐ[ℚ] ℚ := TrivSqZeroExt.fstHom ℚ ℚ ℚ
  have hfst_ε : fstH ε = 0 := rfl
  have hfst_φ : WordPowerSeries.mapAlgHom fstH φ = 1 := by
    refine WordPowerSeries.ext fun w ↦ ?_
    simp [φ, WordPowerSeries.coeff_mapAlgHom, WordPowerSeries.coeff_smul, smul_eq_mul, hfst_ε]
  have hinr_mul : ∀ (q : ℚ) (r : R),
      (TrivSqZeroExt.inr q : R) * r = TrivSqZeroExt.inr (q * r.fst) := fun q r ↦ by
    ext
    · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul, TrivSqZeroExt.fst_inr]
    · simp [TrivSqZeroExt.snd_mul, smul_eq_mul, mul_comm]
  have hfst_alg : ∀ q : ℚ, (algebraMap ℚ R q).fst = q := fun q ↦ rfl
  have hfst_kappaWord : ∀ (u w : List HoffmanLetter),
      ((kappaWord φ u).coeff w).fst =
        (WordPowerSeries.ofWord u : DoubleShuffleSeries ℚ).coeff w := by
    intro u w
    have h1 : (WordPowerSeries.mapAlgHom fstH (kappaSeries φ (WordPowerSeries.ofWord u))).coeff w =
        (WordPowerSeries.ofWord u : DoubleShuffleSeries ℚ).coeff w := by
      rw [mapAlgHom_kappaSeries, hfst_φ, one_kappaSeries, WordPowerSeries.coeff_mapAlgHom,
        WordPowerSeries.coeff_ofWord, WordPowerSeries.coeff_ofWord]
      split_ifs <;> simp
    have h2 := congrArg (fun S : DoubleShuffleSeries R ↦ S.coeff w) (kappaSeries_ofWord φ u)
    have h3 : (WordPowerSeries.mapAlgHom fstH (kappaSeries φ (WordPowerSeries.ofWord u))).coeff w =
        ((kappaWord φ u).coeff w).fst := by
      rw [WordPowerSeries.coeff_mapAlgHom, h2]
      rfl
    exact h3.symm.trans h1
  refine WordPowerSeries.ext fun w ↦ ?_
  rw [coeff_kappaSeries, Finset.sum_eq_single w]
  · have hfst_kw : ((kappaWord φ w).coeff w).fst = 1 := by
      rw [hfst_kappaWord w w, WordPowerSeries.coeff_ofWord_self]
    have hψ_w : ψ.coeff w = TrivSqZeroExt.inr (g.coeff w) := by
      simp only [ψ, WordPowerSeries.coeff_smul, smul_eq_mul, WordPowerSeries.coeff_mapAlgHom, ε]
      rw [hinr_mul]
      change TrivSqZeroExt.inr (1 * (algebraMap ℚ R (g.coeff w)).fst) = _
      rw [hfst_alg, one_mul]
    rw [hψ_w, hinr_mul, hfst_kw, mul_one]
  · intro u _hu huw
    have hfst_kw : ((kappaWord φ u).coeff w).fst = 0 := by
      rw [hfst_kappaWord u w, WordPowerSeries.coeff_ofWord_of_ne huw.symm]
    have hψ_u : ψ.coeff u = TrivSqZeroExt.inr (g.coeff u) := by
      simp only [ψ, WordPowerSeries.coeff_smul, smul_eq_mul, WordPowerSeries.coeff_mapAlgHom, ε]
      rw [hinr_mul]
      change TrivSqZeroExt.inr (1 * (algebraMap ℚ R (g.coeff u)).fst) = _
      rw [hfst_alg, one_mul]
    rw [hψ_u, hinr_mul, hfst_kw, mul_zero]
    rfl
  · intro hnot
    exact absurd (mem_wordsOfLengthLT_succ.mpr le_rfl) hnot

private lemma iharaMul_firstOrder (f₁ f₂ : DoubleShuffleSeries ℚ) :
    let R := TrivSqZeroExt ℚ ℚ
    let ι : ℚ →ₐ[ℚ] R := Algebra.ofId ℚ R
    let ε : R := TrivSqZeroExt.inr 1
    let φ₁ : DoubleShuffleSeries R := 1 + ε • WordPowerSeries.mapAlgHom ι f₁
    let φ₂ : DoubleShuffleSeries R := 1 + ε • WordPowerSeries.mapAlgHom ι f₂
    iharaMul φ₁ φ₂ = 1 + ε • WordPowerSeries.mapAlgHom ι (f₁ + f₂) := by
  intro R ι ε φ₁ φ₂
  have hk : kappaSeries φ₁ φ₂ = φ₂ := by
    have := kappaSeries_inr_eq_self f₁ f₂
    change kappaSeries φ₁ (1 + ε • WordPowerSeries.mapAlgHom ι f₂) = _
    rw [kappaSeries_add, kappaSeries_one, this]
  rw [iharaMul_def, hk]
  have hmul0 : (ε • WordPowerSeries.mapAlgHom ι f₁) * (ε • WordPowerSeries.mapAlgHom ι f₂) = 0 := by
    refine WordPowerSeries.ext fun w ↦ ?_
    rw [WordPowerSeries.coeff_mul, WordPowerSeries.coeff_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [WordPowerSeries.coeff_smul, smul_eq_mul, WordPowerSeries.coeff_mapAlgHom, ε]
    rw [mul_mul_mul_comm, TrivSqZeroExt.inr_mul_inr, zero_mul]
  calc φ₁ * φ₂
      = (1 + ε • WordPowerSeries.mapAlgHom ι f₁) *
          (1 + ε • WordPowerSeries.mapAlgHom ι f₂) := rfl
    _ = 1 + (ε • WordPowerSeries.mapAlgHom ι f₁ + ε • WordPowerSeries.mapAlgHom ι f₂) +
          (ε • WordPowerSeries.mapAlgHom ι f₁) * (ε • WordPowerSeries.mapAlgHom ι f₂) := by
        simp only [add_mul, mul_add, one_mul, mul_one, ← add_assoc]
    _ = 1 + ε • WordPowerSeries.mapAlgHom ι (f₁ + f₂) := by
        rw [hmul0, add_zero, map_add, smul_add]

private lemma isShufflePrimitive_zero : IsShufflePrimitive (0 : DoubleShuffleSeries ℚ) := by
  intro u v _ _
  rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
  exact List.sum_eq_zero fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨w, _hw, rfl⟩
    simp [shufflePairing_ofWord]

private lemma isStufflePrimitive_zero :
    IsStufflePrimitive (projY (0 : DoubleShuffleSeries ℚ) + linCorr 0) := by
  intro u v _ _
  have h0 : projY (0 : DoubleShuffleSeries ℚ) + linCorr 0 = 0 := by simp [linCorr_zero]
  rw [h0, StuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
  exact List.sum_eq_zero fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨w, _hw, rfl⟩
    simp [stufflePairing_ofWord]

/-- **Nontrivial Non-Identity $\mathsf{DM}_0$ Witness**: there exists a commutative
$\mathbb{Q}$-algebra `R` and a non-identity series `φ ≠ 1` in `DM_0(R)` such that both
`iharaMul φ φ` and `iharaInv φ` belong to `DM_0(R)` unconditionally under standard Lean axioms. -/
theorem exists_nontrivial_dmZero_iharaMul_iharaInv :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (φ : DoubleShuffleSeries R),
      φ ≠ 1 ∧ IsInDMZero φ ∧ IsInDMZero (iharaMul φ φ) ∧ IsInDMZero (iharaInv φ) := by
  let R := TrivSqZeroExt ℚ ℚ
  let ι : ℚ →ₐ[ℚ] R := Algebra.ofId ℚ R
  let ε : R := TrivSqZeroExt.inr 1
  let f := dm0GenThree.val
  let φ : DoubleShuffleSeries R := 1 + ε • WordPowerSeries.mapAlgHom ι f
  let ψ : DoubleShuffleSeries R := 1 + ε • WordPowerSeries.mapAlgHom ι (-f)
  refine ⟨R, inferInstance, inferInstance, φ, ?_, ?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun S : DoubleShuffleSeries R ↦ (S.coeff [.x, .x, .y]).snd) h
    have hne :
        (φ.coeff [.x, .x, .y]).snd ≠ ((1 : DoubleShuffleSeries R).coeff [.x, .x, .y]).snd := by
      simp [φ, ε, ι, f, dm0GenThree]
    exact hne hc
  · have hdm := dm0GenThree_spec.2.1
    have hDM : IsInDM (1 + ε • WordPowerSeries.mapAlgHom ι f +
        (TrivSqZeroExt.inr (0 : ℚ) : R) • WordPowerSeries.mapAlgHom ι 0) :=
      isInDM_one_add_inr_smul (1 : ℚ) (0 : ℚ) f 0 dm0GenThree.coeff_nil hdm.1 hdm.2.1 hdm.2.2.2.1
        hdm.2.2.2.2 rfl rfl rfl isShufflePrimitive_zero isStufflePrimitive_zero
    have hφeq : φ = 1 + ε • WordPowerSeries.mapAlgHom ι f +
        (TrivSqZeroExt.inr (0 : ℚ) : R) • WordPowerSeries.mapAlgHom ι 0 := by simp [φ, ε]
    have hxy : φ.coeff [.x, .y] = 0 := by
      have hx := hdm.2.2.1
      simp [φ, ε, ι, f, hx]
    exact ⟨hφeq ▸ hDM, hxy⟩
  · rw [iharaMul_firstOrder f f]
    have hdm2 := dm0Submodule.smul_mem (2 : ℚ) dm0GenThree_spec.2.1
    rcases hdm2 with ⟨h2_x, h2_y, _h2_xy, h2_sh, h2_st⟩
    have h2eq : ((2 : ℚ) • dm0GenThree).val = f + f := by
      change (2 : ℚ) • dm0GenThree.val = f + f
      rw [two_smul]
    have hDM := isInDM_one_add_inr_smul (1 : ℚ) (0 : ℚ) (f + f) 0
      (by simp [f, dm0GenThree.coeff_nil])
      (by simpa [f, h2eq] using h2_x) (by simpa [f, h2eq] using h2_y)
      (by simpa [f, h2eq] using h2_sh) (by simpa [f, h2eq] using h2_st)
      rfl rfl rfl isShufflePrimitive_zero isStufflePrimitive_zero
    have hxy : (1 + ε • WordPowerSeries.mapAlgHom ι (f + f)).coeff [.x, .y] = 0 := by
      have hfx : f.coeff [.x, .y] = 0 := dm0GenThree_spec.2.1.2.2.1
      simp [ε, ι, hfx]
    refine ⟨?_, hxy⟩
    simpa [ε] using hDM
  · have hmul1 : iharaMul φ ψ = 1 := by
      rw [iharaMul_firstOrder f (-f)]
      simp
    have hφ_nil : φ.coeff [] = 1 := by simp [φ, f, dm0GenThree.coeff_nil]
    have hinv_eq : iharaInv φ = ψ := by
      calc iharaInv φ = iharaMul (iharaInv φ) 1 := (iharaMul_one _).symm
        _ = iharaMul (iharaInv φ) (iharaMul φ ψ) := by rw [hmul1]
        _ = iharaMul (iharaMul (iharaInv φ) φ) ψ := (iharaMul_assoc (by simp) hφ_nil ψ).symm
        _ = ψ := by rw [iharaInv_iharaMul_self hφ_nil, one_iharaMul]
    rw [hinv_eq]
    have hdmneg := dm0Submodule.neg_mem dm0GenThree_spec.2.1
    rcases hdmneg with ⟨hn_x, hn_y, _hn_xy, hn_sh, hn_st⟩
    have hnegeq : (-dm0GenThree).val = -f := rfl
    have hDM := isInDM_one_add_inr_smul (1 : ℚ) (0 : ℚ) (-f) 0
      (by simp [f, dm0GenThree.coeff_nil])
      (by simpa [hnegeq] using hn_x) (by simpa [hnegeq] using hn_y)
      (by simpa [hnegeq] using hn_sh) (by simpa [hnegeq] using hn_st)
      rfl rfl rfl isShufflePrimitive_zero isStufflePrimitive_zero
    have hxy : ψ.coeff [.x, .y] = 0 := by
      have hfx : f.coeff [.x, .y] = 0 := dm0GenThree_spec.2.1.2.2.1
      simp [ψ, ε, ι, hfx]
    refine ⟨?_, hxy⟩
    simpa [ψ, ε] using hDM

/-- **Sharpness of `μ = 0` in `isInDMZero_iharaMul_and_iharaInv`**: there exists a commutative
$\mathbb{Q}$-algebra `R`, a nonzero scalar `μ ≠ 0`, and `G ∈ DM_μ(R)` such that
`iharaMul G G ∉ DM_μ(R)` unconditionally under standard Lean axioms. -/
theorem exists_ne_zero_not_isInDMLambda_iharaMul :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (μ : R) (G : DoubleShuffleSeries R),
      μ ≠ 0 ∧ IsInDMLambda μ G ∧ ¬ IsInDMLambda μ (iharaMul G G) := by
  let R := TrivSqZeroExt ℚ ℚ
  let ι : ℚ →ₐ[ℚ] R := Algebra.ofId ℚ R
  let μ : R := TrivSqZeroExt.inr 1
  let G : DoubleShuffleSeries R := 1 + μ • WordPowerSeries.mapAlgHom ι dm2Series
  have hμ : μ ≠ 0 := fun h ↦ by
    have := congrArg TrivSqZeroExt.snd h
    simp [μ] at this
  have hnil : dm2Series.coeff [] = 0 := dm2Series_coeff_eq_zero_of_length_ne_two (by simp)
  have hx : dm2Series.coeff [.x] = 0 := dm2Series_coeff_eq_zero_of_length_ne_two (by simp)
  have hy : dm2Series.coeff [.y] = 0 := dm2Series_coeff_eq_zero_of_length_ne_two (by simp)
  have hDM := isInDM_one_add_inr_smul (1 : ℚ) (0 : ℚ) dm2Series 0 hnil hx hy
    dm2Series_isShufflePrimitive dm2Series_isStufflePrimitive rfl rfl rfl
    isShufflePrimitive_zero isStufflePrimitive_zero
  have hG_DM : IsInDM G := by simpa [G, μ] using hDM
  have hG_xy : G.coeff [.x, .y] = μ := by
    have h2 : dm2Series.coeff [.x, .y] = 1 := by simp [dm2Series]
    simp [G, ι, h2]
  have hG : IsInDMLambda μ G := ⟨hG_DM, hG_xy⟩
  exact ⟨R, inferInstance, inferInstance, μ, G, hμ, hG,
    not_isInDMLambda_iharaMul_of_ne_zero hμ hG hG⟩

private lemma dm0GenThree_val_eq :
    dm0GenThree.val =
      WordPowerSeries.ofWord [.x, .x, .y] - (2 : ℚ) • WordPowerSeries.ofWord [.x, .y, .x] +
        WordPowerSeries.ofWord [.y, .x, .x] + WordPowerSeries.ofWord [.x, .y, .y] -
        (2 : ℚ) • WordPowerSeries.ofWord [.y, .x, .y] + WordPowerSeries.ofWord [.y, .y, .x] := by
  ext w
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp [dm0GenThree, WordPowerSeries.coeff_ofWord]
  · cases a <;> simp [dm0GenThree, WordPowerSeries.coeff_ofWord]
  · cases a <;> cases b <;> simp [dm0GenThree, WordPowerSeries.coeff_ofWord]
  · cases a <;> cases b <;> cases c <;>
      norm_num [dm0GenThree, WordPowerSeries.coeff_ofWord]
  · simp [dm0GenThree_coeff_eq_zero_of_length_ne_three, WordPowerSeries.coeff_ofWord]

/-- **Sharpness of `dm0Submodule` Membership in `dm0Submodule_lie_mem`**: taking the
non-$\mathfrak{dm}_0$ element `f := ⟨WordPowerSeries.ofWord [.x, .y], rfl⟩` and the nontrivial
element `dm0GenThree ∈ dm0Submodule`, their Ihara Lie bracket `⁅f, dm0GenThree⁆` fails
shuffle-primitivity on `[x, y] ⧢ [x, y, x]` (pairing to `6 ≠ 0`) and hence escapes
`dm0Submodule`. -/
theorem bracket_ofWord_xy_dm0GenThree_not_mem_dm0Submodule :
    let f : IharaLie := ⟨WordPowerSeries.ofWord [.x, .y], rfl⟩
    f ∉ dm0Submodule ∧ dm0GenThree ∈ dm0Submodule ∧ dm0GenThree ≠ 0 ∧
      ⁅f, dm0GenThree⁆ ∉ dm0Submodule := by
  intro f
  have hf_not : f ∉ dm0Submodule := fun hf ↦ by
    have := hf.2.2.1
    simp [f] at this
  have hmem : dm0GenThree ∈ dm0Submodule := dm0GenThree_spec.2.1
  have hne : dm0GenThree ≠ 0 := dm0GenThree_spec.1
  refine ⟨hf_not, hmem, hne, fun hbr ↦ ?_⟩
  have hsh := hbr.2.2.2.1 [.x, .y] [.x, .y, .x] (by decide) (by decide)
  rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum] at hsh
  have hcalc : (List.map (⇑(shufflePairing ⁅f, dm0GenThree⁆.val))
      (List.map ShuffleAlgebra.ofWord
        (listShuffle [.x, .y] [.x, .y, .x]))).sum = (6 : ℚ) := by
    have hbr_val : ⁅f, dm0GenThree⁆.val =
        iharaDeriv (WordPowerSeries.ofWord [.x, .y]) dm0GenThree.val -
          iharaDeriv dm0GenThree.val (WordPowerSeries.ofWord [.x, .y]) +
        (WordPowerSeries.ofWord [.x, .y] * dm0GenThree.val -
          dm0GenThree.val * WordPowerSeries.ofWord [.x, .y]) := rfl
    have hf_nil : (WordPowerSeries.ofWord [.x, .y] : DoubleShuffleSeries ℚ).coeff [] = 0 := by
      simp [WordPowerSeries.coeff_ofWord]
    have hd_g : iharaDeriv dm0GenThree.val (WordPowerSeries.ofWord [.x, .y]) =
        iharaDerivWord dm0GenThree.val [.x, .y] :=
      iharaDeriv_ofWord dm0GenThree.coeff_nil [.x, .y]
    have hd_f : iharaDeriv (WordPowerSeries.ofWord [.x, .y]) dm0GenThree.val =
        iharaDerivWord (WordPowerSeries.ofWord [.x, .y]) [.x, .x, .y] +
          (-(2 : ℚ)) • iharaDerivWord (WordPowerSeries.ofWord [.x, .y]) [.x, .y, .x] +
          iharaDerivWord (WordPowerSeries.ofWord [.x, .y]) [.y, .x, .x] +
          iharaDerivWord (WordPowerSeries.ofWord [.x, .y]) [.x, .y, .y] +
          (-(2 : ℚ)) • iharaDerivWord (WordPowerSeries.ofWord [.x, .y]) [.y, .x, .y] +
          iharaDerivWord (WordPowerSeries.ofWord [.x, .y]) [.y, .y, .x] := by
      rw [dm0GenThree_val_eq]
      simp only [sub_eq_add_neg, ← neg_smul, iharaDeriv_add_right, iharaDeriv_smul_right,
        iharaDeriv_ofWord hf_nil]
    rw [hbr_val, hd_g, hd_f, dm0GenThree_val_eq]
    simp only [iharaDerivWord_cons_x, iharaDerivWord_cons_y, iharaDerivWord_nil,
      WordPowerSeries.ofWord_nil, mul_one, mul_zero, add_zero]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      WordPowerSeries.ofWord_mul_ofWord, List.cons_append, List.nil_append,
      List.map_map, Function.comp_def, shufflePairing_ofWord, listShuffle_cons_cons,
      listShuffle_nil_left, listShuffle_nil_right]
    norm_num [WordPowerSeries.coeff_add, WordPowerSeries.coeff_sub, WordPowerSeries.coeff_smul,
      WordPowerSeries.coeff_ofWord]
  rw [hcalc] at hsh
  norm_num at hsh

/-- **Sharpness of `hL : L.toSubmodule = dm0Submodule` in
`exists_formalMZVAlgebra_algEquiv_polyTensorUEADual`**: the trivial Lie subalgebra
`⊥ ≤ IharaLie` satisfies `(⊥ : LieSubalgebra ℚ IharaLie).toSubmodule ≠ dm0Submodule`
(since `dm0GenThree ∈ dm0Submodule` and `dm0GenThree ≠ 0`) and admits no $\mathbb{Q}$-algebra
isomorphism `FormalMZVAlgebra ≃ₐ[ℚ] Polynomial ℚ ⊗[ℚ] GradedDualUEA ⊥` sending `zetaFormal [2]`
to `X ⊗ 1` (proven unconditionally under standard Lean axioms by lifting a $2$-dimensional
square-zero double shuffle point `(dm2Series, dm0GenThree)` via `dmEquivAlgHom`). -/
theorem not_exists_formalMZVAlgebra_algEquiv_polyTensorUEADual_bot :
    (⊥ : LieSubalgebra ℚ IharaLie).toSubmodule ≠ dm0Submodule ∧
      ¬ ∃ e : FormalMZVAlgebra ≃ₐ[ℚ]
          TensorProduct ℚ (Polynomial ℚ) (GradedDualUEA (⊥ : LieSubalgebra ℚ IharaLie)),
        e (zetaFormal [2]) = Polynomial.X ⊗ₜ[ℚ] 1 := by
  refine ⟨fun hbot ↦ ?_, ?_⟩
  · have hmem : dm0GenThree ∈ (⊥ : LieSubalgebra ℚ IharaLie).toSubmodule := by
      rw [hbot]; exact dm0GenThree_spec.2.1
    rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_bot] at hmem
    exact dm0GenThree_spec.1 hmem
  · rintro ⟨e, _⟩
    let L0 : LieSubalgebra ℚ IharaLie := ⊥
    have hL0_empty : IsEmpty (LieHomogeneousBasisIdx L0) := by
      refine ⟨fun ⟨n, k⟩ ↦ ?_⟩
      have hlw : lieWeight L0 n = ⊥ := by
        rw [eq_bot_iff]
        intro x _
        rw [Submodule.mem_bot]
        apply Subtype.ext
        exact (LieSubalgebra.mem_bot (x : IharaLie)).mp x.prop
      have hfr : Module.finrank ℚ (lieWeight L0 n) = 0 := by rw [hlw, finrank_bot]
      exact Fin.elim0 (Fin.cast hfr k)
    have hdual_range : ∀ y : GradedDualUEA L0, ∃ c : ℚ, y = algebraMap ℚ (GradedDualUEA L0) c := by
      intro y
      let ed := gradedDualUEAMvPolyEquiv L0
      let p := ed y
      have hp : p = MvPolynomial.C (p.coeff 0) := by
        ext d
        have hd0 : d = 0 := Finsupp.ext fun i ↦ hL0_empty.elim i
        subst hd0
        simp
      refine ⟨p.coeff 0, ?_⟩
      apply ed.injective
      rw [AlgEquiv.commutes]
      exact hp
    let R := TrivSqZeroExt ℚ (Fin 2 → ℚ)
    let v₁ : Fin 2 → ℚ := ![1, 0]
    let v₂ : Fin 2 → ℚ := ![0, 1]
    let ι : ℚ →ₐ[ℚ] R := Algebra.ofId ℚ R
    let φ : DoubleShuffleSeries R :=
      1 + (TrivSqZeroExt.inr v₁ : R) • WordPowerSeries.mapAlgHom ι dm2Series +
        (TrivSqZeroExt.inr v₂ : R) • WordPowerSeries.mapAlgHom ι dm0GenThree.val
    have hnil2 : dm2Series.coeff [] = 0 := dm2Series_coeff_eq_zero_of_length_ne_two (by simp)
    have hx2 : dm2Series.coeff [.x] = 0 := dm2Series_coeff_eq_zero_of_length_ne_two (by simp)
    have hy2 : dm2Series.coeff [.y] = 0 := dm2Series_coeff_eq_zero_of_length_ne_two (by simp)
    have hdm3 := dm0GenThree_spec.2.1
    have hφ_DM : IsInDM φ :=
      isInDM_one_add_inr_smul v₁ v₂ dm2Series dm0GenThree.val hnil2 hx2 hy2
        dm2Series_isShufflePrimitive dm2Series_isStufflePrimitive dm0GenThree.coeff_nil
        hdm3.1 hdm3.2.1 hdm3.2.2.2.1 hdm3.2.2.2.2
    let g : FormalMZVAlgebra →ₐ[ℚ] R := dmEquivAlgHom R ⟨φ, hφ_DM⟩
    let hcomp : TensorProduct ℚ (Polynomial ℚ) (GradedDualUEA L0) →ₐ[ℚ] R :=
      g.comp e.symm.toAlgHom
    let hpoly : Polynomial ℚ →ₐ[ℚ] R := hcomp.comp Algebra.TensorProduct.includeLeft
    have hfactor : ∀ z : TensorProduct ℚ (Polynomial ℚ) (GradedDualUEA L0),
        ∃ p : Polynomial ℚ, hcomp z = hpoly p := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul p y =>
        rcases hdual_range y with ⟨c, rfl⟩
        refine ⟨c • p, ?_⟩
        simp only [hpoly, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      | add x y hx hy =>
        rcases hx with ⟨px, hpx⟩
        rcases hy with ⟨py, hpy⟩
        exact ⟨px + py, by simp [map_add, hpx, hpy]⟩
    have hpow : ∀ n : ℕ, ∃ r : ℚ,
        (hpoly (Polynomial.X ^ n)).snd = r • (hpoly Polynomial.X).snd := by
      intro n
      induction n with
      | zero => exact ⟨0, by rw [pow_zero, map_one, TrivSqZeroExt.snd_one, zero_smul]⟩
      | succ k ih =>
        rcases ih with ⟨rk, hrk⟩
        have hmul_snd : ∀ x y : R,
            (x * y).snd = x.fst • y.snd + y.fst • x.snd := fun x y ↦ by
          rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
        rw [pow_succ', map_mul, hmul_snd, hrk, ← mul_smul, ← add_smul]
        exact ⟨_, rfl⟩
    have hspan : ∀ p : Polynomial ℚ,
        ∃ r : ℚ, (hpoly p).snd = r • (hpoly Polynomial.X).snd := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rcases hp with ⟨rp, hrp⟩
        rcases hq with ⟨rq, hrq⟩
        exact ⟨rp + rq, by rw [map_add, TrivSqZeroExt.snd_add, hrp, hrq, add_smul]⟩
      | monomial n a =>
        rcases hpow n with ⟨r, hr⟩
        refine ⟨a * r, ?_⟩
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.C_eq_algebraMap,
          AlgHom.commutes]
        have hC : ∀ (c : ℚ) (x : R), (algebraMap ℚ R c * x).snd = c • x.snd := fun c x ↦ by
          rw [← Algebra.smul_def, TrivSqZeroExt.snd_smul]
        rw [hC a, hr, mul_smul]
    have hsurj : ∀ a : FormalMZVAlgebra, ∃ r : ℚ, (g a).snd = r • (hpoly Polynomial.X).snd := by
      intro a
      rcases hfactor (e a) with ⟨p, hp⟩
      have hga : g a = hcomp (e a) := by
        simp [hcomp]
      rw [hga, hp]
      exact hspan p
    have hg_z2 : (g (zetaFormal [2])).snd = v₁ := by
      have hval : g (zetaFormal [2]) = φ.coeff [.x, .y] := by
        simp [g, dmEquivAlgHom_apply_zetaFormal, wordYToX_cons, wordYToX_nil]
      have hdm2_xy : dm2Series.coeff [.x, .y] = 1 := by simp [dm2Series]
      have hdm3_xy : dm0GenThree.val.coeff [.x, .y] = 0 := hdm3.2.2.1
      rw [hval]
      simp [φ, ι, hdm2_xy, hdm3_xy]
    have hg_z21 : (g (zetaFormal [2, 1])).snd = v₂ := by
      have hval : g (zetaFormal [2, 1]) = φ.coeff [.x, .y, .y] := by
        simp [g, dmEquivAlgHom_apply_zetaFormal, wordYToX_cons, wordYToX_nil]
      have hdm2_xyy : dm2Series.coeff [.x, .y, .y] = 0 :=
        dm2Series_coeff_eq_zero_of_length_ne_two (by decide)
      have hdm3_xyy : dm0GenThree.val.coeff [.x, .y, .y] = 1 := rfl
      rw [hval]
      simp [φ, ι, hdm2_xyy, hdm3_xyy]
    rcases hsurj (zetaFormal [2]) with ⟨r₁, hr₁⟩
    rcases hsurj (zetaFormal [2, 1]) with ⟨r₂, hr₂⟩
    rw [hg_z2] at hr₁
    rw [hg_z21] at hr₂
    have hv10 := congrFun hr₁ 0
    have hv11 := congrFun hr₁ 1
    have hv21 := congrFun hr₂ 1
    simp only [v₁, v₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul] at hv10 hv11 hv21
    have hw0 : (hpoly Polynomial.X).snd 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hv10
      norm_num at hv10
    have hw1 : (hpoly Polynomial.X).snd 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero] at hv21
      norm_num at hv21
    have hr10 : r₁ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hv10; norm_num at hv10
    have hw1_zero : (hpoly Polynomial.X).snd 1 = 0 := by
      have : r₁ * (hpoly Polynomial.X).snd 1 = 0 := hv11.symm
      exact (mul_eq_zero.mp this).resolve_left hr10
    exact hw1 hw1_zero

end CompanionWitnesses

end PaperLib.MultipleZeta
