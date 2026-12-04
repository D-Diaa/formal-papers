module

public import PaperLib.AlgebraicGeometry.Morphisms.OpenSection
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.AlgebraicGeometry.BaseChangeSection

import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Test-Scheme Points, Cofinite Local Solvability, and Local-Global Obstructions

Under standard Lean axioms, this module develops functorial points of scheme morphisms over test
schemes, family-indexed everywhere and cofinite local solvability, zero-locus finiteness on
Dedekind spectra, and an arithmetic biquadratic counterexample to the Hasse principle over
$\mathbb{Z}$ and $\mathbb{Q}$:

- **Test-scheme points and cofinite local solvability** (`HasPointOver`,
  `pointOverEquivPullbackSection`, `pointOverSpecAlgebraMapEquivAlgHom`, `HasEverywherePointOver`,
  `HasCofinitePointOver`): canonical graph bijection with global sections of $T \times_S X \to T$,
  bridges to `HasSectionOn` and `HasGlobalSection`, stalk-to-residue specialization, affine
  $R$-algebra homomorphism bijection via `TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom`, and
  cofinite-open section bridges to stalk and residue-field points.
- **Zero-locus finiteness on Dedekind spectra**
  (`compl_finite_of_nonempty_opens_Spec_dedekindDomain`): every nonzero element of a Dedekind
  domain (including fields) lies in finitely many height-one primes and has finite Zariski zero
  locus, so every nonempty open of $\mathrm{Spec}\,R$ has finite complement.
- **Quadratic-character cofinite $p$-adic solvability and local-global obstruction**
  (`biquadraticProdPoly`): $(X^2 - a)(X^2 - b)(X^2 - ab) \in \mathbb{Z}[X]$ has a mod-$p$ root for
  every prime $p$ and lifts to $\mathbb{Z}_p$ for all odd primes $p \nmid ab$; at
  $(a, b) = (2, 17)$, its affine model over $\mathrm{Spec}\,\mathbb{Z}$ admits $\mathbb{R}$-,
  $\mathbb{Z}_p$-, $\mathbb{Q}_p$-, and $\mathbb{F}_p$-points for every prime $p$, yet admits no
  $\mathbb{Q}$-point and no dense-open, almost-global, or global section.

## Main definitions

- `PaperLib.AlgebraicGeometry.Morphisms.HasPointOver`: existence of a $T$-point $x : T \to X$
  lifting a test morphism $g : T \to S$ along $f : X \to S$.
- `PaperLib.AlgebraicGeometry.Morphisms.pointOverEquivPullbackSection`: canonical graph bijection
  between $T$-points of $f$ over $g$ and global sections of `pullback.fst g f`.
- `PaperLib.AlgebraicGeometry.Morphisms.pointOverSpecAlgebraMapEquivAlgHom`: canonical affine
  bijection between points of $\mathrm{Spec}\,A \to \mathrm{Spec}\,R$ over
  $\mathrm{Spec}\,B \to \mathrm{Spec}\,R$ and $R$-algebra homomorphisms $A \to_R B$.
- `PaperLib.AlgebraicGeometry.Morphisms.HasEverywherePointOver`,
  `PaperLib.AlgebraicGeometry.Morphisms.HasCofinitePointOver`: everywhere and cofinite
  family-indexed local solvability predicates along a test family $g_i : T_i \to S$.
- `PaperLib.AlgebraicGeometry.Morphisms.biquadraticProdPoly`: the monic degree-$6$ integer
  polynomial $(X^2 - a)(X^2 - b)(X^2 - ab) \in \mathbb{Z}[X]$.

## Main results

- `PaperLib.AlgebraicGeometry.Morphisms.hasPointOver_ι_iff_hasSectionOn`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasPointOver_id_iff_hasGlobalSection`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasPointOver_iff_hasGlobalSection_pullback_fst`,
  `PaperLib.AlgebraicGeometry.Morphisms.HasPointOver.fromSpecResidueField_of_fromSpecStalk`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasPointOver_Spec_algebraMap_iff`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasPointOver_Spec_algebraMap_adjoinRoot_iff`: open and
  global section bridges, pullback-section equivalence, stalk-to-residue specialization, and affine
  polynomial-root criteria.
- `PaperLib.AlgebraicGeometry.Morphisms.HasSectionOn.hasCofinitePointOver_fromSpecStalk`,
  `PaperLib.AlgebraicGeometry.Morphisms.HasSectionOn.hasCofinitePointOver_fromSpecResidueField`:
  cofinite-open section bridges to stalk and residue-field points.
- `PaperLib.AlgebraicGeometry.Morphisms.finite_heightOneSpectrum_mem_asIdeal`,
  `PaperLib.AlgebraicGeometry.Morphisms.finite_zeroLocus_singleton_of_ne_zero`,
  `PaperLib.AlgebraicGeometry.Morphisms.finite_compl_basicOpen_of_ne_zero`,
  `PaperLib.AlgebraicGeometry.Morphisms.compl_finite_of_nonempty_opens_Spec_dedekindDomain`:
  finiteness of height-one prime divisors, principal Zariski zero loci, and complements of nonempty
  opens on Dedekind spectra.
- `PaperLib.AlgebraicGeometry.Morphisms.exists_aeval_zmod_biquadraticProdPoly`,
  `PaperLib.AlgebraicGeometry.Morphisms.exists_aeval_padicInt_biquadraticProdPoly_of_not_dvd`,
  `PaperLib.AlgebraicGeometry.Morphisms.finite_not_exists_aeval_padicInt_biquadraticProdPoly`:
  universal mod-$p$ solvability and cofinite $p$-adic integral solvability of
  $(X^2 - a)(X^2 - b)(X^2 - ab)$.
- `PaperLib.AlgebraicGeometry.Morphisms.exists_aeval_real_biquadraticProdPoly_two_seventeen`,
  `PaperLib.AlgebraicGeometry.Morphisms.exists_aeval_padicInt_biquadraticProdPoly_two_seventeen`,
  `PaperLib.AlgebraicGeometry.Morphisms.not_exists_aeval_rat_biquadraticProdPoly_two_seventeen`,
  `PaperLib.AlgebraicGeometry.Morphisms.not_exists_eval_int_biquadraticProdPoly_two_seventeen`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasPointOver_biquadratic_two_seventeen_real`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasPointOver_biquadratic_two_seventeen_padicInt`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasPointOver_biquadratic_two_seventeen_padic`,
  `PaperLib.AlgebraicGeometry.Morphisms.hasPointOver_biquadratic_two_seventeen_zmod`,
  `PaperLib.AlgebraicGeometry.Morphisms.not_hasPointOver_biquadratic_two_seventeen_rat`,
  `PaperLib.AlgebraicGeometry.Morphisms.not_hasDenseOpenSection_biquadratic_two_seventeen`,
  `PaperLib.AlgebraicGeometry.Morphisms.not_hasAlmostGlobalSection_biquadratic_two_seventeen`,
  `PaperLib.AlgebraicGeometry.Morphisms.not_hasGlobalSection_biquadratic_two_seventeen`:
  everywhere-local solvability and global/open-section obstructions for
  $(X^2 - 2)(X^2 - 17)(X^2 - 34)$ at polynomial and scheme levels.

## References

- [A. Skorobogatov, *Torsors and Rational Points*][skorobogatov_2001], Cambridge University Press,
  2001, doi:10.1017/cbo9780511549588.
- [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Grundlehren der mathematischen
  Wissenschaften 322, Springer, 1999, doi:10.1007/978-3-662-03983-0.
- [B. Poonen, *Rational Points on Varieties*][poonen_2017], Graduate Studies in Mathematics 186,
  American Mathematical Society, 2017, doi:10.1090/gsm/186.
- [Q. Liu, *Algebraic Geometry and Arithmetic Curves*][liu_2002], Oxford University Press, 2002,
  doi:10.1093/oso/9780198502845.001.0001.
- [H. Reichardt, *Einige im Kleinen überall lösbare, im Großen unlösbare diophantische
  Gleichungen*][reichardt_1942_hasse], J. Reine Angew. Math. 184 (1942), 12–18,
  doi:10.1515/crll.1942.184.12.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial

namespace PaperLib.AlgebraicGeometry.Morphisms

universe u

/-! ### 1. Test-scheme points and cofinite-index local solvability -/

section PointOver

variable {X Y S T T' : Scheme.{u}}

/-- A scheme morphism $f : X \to S$ admits a point over a test morphism $g : T \to S$ if $g$
factors through $f$, i.e., there exists $x : T \to X$ with $x \circ f = g$ in diagrammatic order
($f \circ x = g$ as maps of schemes). -/
def HasPointOver (f : X ⟶ S) (g : T ⟶ S) : Prop :=
  ∃ x : T ⟶ X, x ≫ f = g

/-- Definitional equality for `HasPointOver`. -/
lemma hasPointOver_def (f : X ⟶ S) (g : T ⟶ S) :
    HasPointOver f g = (∃ x : T ⟶ X, x ≫ f = g) := by rfl

/-- Unfolding equivalence characterizing `HasPointOver f g` by `∃ x : T ⟶ X, x ≫ f = g`. -/
@[grind =]
lemma hasPointOver_iff {f : X ⟶ S} {g : T ⟶ S} :
    HasPointOver f g ↔ ∃ x : T ⟶ X, x ≫ f = g := by rfl

/-- Functoriality in the test scheme: pulling a $T$-point of $f$ over $g : T \to S$ back along
$h : T' \to T$ yields a $T'$-point over $h \gg g$. -/
theorem HasPointOver.comp_left {f : X ⟶ S} {g : T ⟶ S} (hf : HasPointOver f g) (h : T' ⟶ T) :
    HasPointOver f (h ≫ g) := by
  rcases hf with ⟨x, hx⟩
  exact ⟨h ≫ x, by rw [Category.assoc, hx]⟩

/-- Covariant functoriality over $S$: if $h : X \to Y$ satisfies $h \gg f' = f$, any $T$-point of
$f$ over $g$ pushes forward along $h$ to a $T$-point of $f'$ over $g$. -/
theorem HasPointOver.of_comp {f : X ⟶ S} {f' : Y ⟶ S} {g : T ⟶ S} {h : X ⟶ Y}
    (hh : h ≫ f' = f) (hf : HasPointOver f g) :
    HasPointOver f' g := by
  rcases hf with ⟨x, hx⟩
  exact ⟨x ≫ h, by rw [Category.assoc, hh, hx]⟩

/-- Admitting a point over an open immersion $U.\iota : U \hookrightarrow S$ is equivalent to
admitting an open section of $f : X \to S$ on $U$. -/
@[simp]
theorem hasPointOver_ι_iff_hasSectionOn {f : X ⟶ S} (U : S.Opens) :
    HasPointOver f U.ι ↔ HasSectionOn f U := by
  rw [hasPointOver_iff, hasSectionOn_iff]

/-- Having a point over the identity $\mathrm{id}_S$ is equivalent to admitting a global section
$s : S \to X$ with $s \gg f = \mathrm{id}_S$. -/
theorem hasPointOver_id_iff {f : X ⟶ S} :
    HasPointOver f (𝟙 S) ↔ ∃ s : S ⟶ X, s ≫ f = 𝟙 S := by rfl

/-- Admitting a point over $\mathrm{id}_S$ is equivalent to `HasGlobalSection f`. -/
@[simp]
theorem hasPointOver_id_iff_hasGlobalSection {f : X ⟶ S} :
    HasPointOver f (𝟙 S) ↔ HasGlobalSection f := by
  rw [hasPointOver_iff, hasGlobalSection_iff]

/-- **Canonical graph bijection**: $T$-points $x : T \to X$ of $f : X \to S$ over $g : T \to S$
stand in bijection with global sections $\sigma : T \to T \times_S X$ of the first pullback
projection $\mathrm{fst} : T \times_S X \to T$, via $x \mapsto \Gamma_x$
(`TauCeti.AlgebraicGeometry.graphSection`) and $\sigma \mapsto \sigma \gg \mathrm{snd}$. -/
noncomputable def pointOverEquivPullbackSection (f : X ⟶ S) (g : T ⟶ S) :
    {x : T ⟶ X // x ≫ f = g} ≃ {σ : T ⟶ pullback g f // σ ≫ pullback.fst g f = 𝟙 T} where
  toFun x :=
    ⟨TauCeti.AlgebraicGeometry.graphSection (T := Over.mk g) (Over.homMk x.1 x.2),
      TauCeti.AlgebraicGeometry.graphSection_fst (T := Over.mk g) (Over.homMk x.1 x.2)⟩
  invFun σ :=
    ⟨σ.1 ≫ pullback.snd g f, by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, σ.2, Category.id_comp]⟩
  left_inv x := Subtype.ext <|
    TauCeti.AlgebraicGeometry.graphSection_snd (T := Over.mk g) (Over.homMk x.1 x.2)
  right_inv σ := Subtype.ext <| by
    apply pullback.hom_ext
    · exact (TauCeti.AlgebraicGeometry.graphSection_fst (T := Over.mk g) _).trans σ.2.symm
    · exact TauCeti.AlgebraicGeometry.graphSection_snd (T := Over.mk g) _

/-- Definitional formula for the underlying morphism of `pointOverEquivPullbackSection` via
`TauCeti.AlgebraicGeometry.graphSection`. -/
lemma pointOverEquivPullbackSection_def (f : X ⟶ S) (g : T ⟶ S)
    (x : {x : T ⟶ X // x ≫ f = g}) :
    (pointOverEquivPullbackSection f g x).1 =
      TauCeti.AlgebraicGeometry.graphSection (T := Over.mk g) (Over.homMk x.1 x.2) := by rfl

/-- The graph section associated to a $T$-point $x$ is a section of `pullback.fst g f`. -/
@[reassoc (attr := simp)]
theorem coe_pointOverEquivPullbackSection_apply_fst (f : X ⟶ S) (g : T ⟶ S)
    (x : {x : T ⟶ X // x ≫ f = g}) :
    (pointOverEquivPullbackSection f g x).1 ≫ pullback.fst g f = 𝟙 T :=
  (pointOverEquivPullbackSection f g x).2

/-- Composing the graph section of a $T$-point $x$ with `pullback.snd g f` recovers $x$. -/
@[reassoc (attr := simp)]
theorem coe_pointOverEquivPullbackSection_apply_snd (f : X ⟶ S) (g : T ⟶ S)
    (x : {x : T ⟶ X // x ≫ f = g}) :
    (pointOverEquivPullbackSection f g x).1 ≫ pullback.snd g f = x.1 :=
  TauCeti.AlgebraicGeometry.graphSection_snd (T := Over.mk g) (Over.homMk x.1 x.2)

/-- The inverse of `pointOverEquivPullbackSection` postcomposes a pullback section with
`pullback.snd g f`. -/
@[simp]
theorem coe_pointOverEquivPullbackSection_symm_apply (f : X ⟶ S) (g : T ⟶ S)
    (σ : {σ : T ⟶ pullback g f // σ ≫ pullback.fst g f = 𝟙 T}) :
    ((pointOverEquivPullbackSection f g).symm σ).1 = σ.1 ≫ pullback.snd g f := by rfl

/-- A morphism $f : X \to S$ admits a point over $g : T \to S$ iff `pullback.fst g f` admits a
section $\sigma : T \to T \times_S X$. -/
theorem hasPointOver_iff_exists_pullback_section {f : X ⟶ S} {g : T ⟶ S} :
    HasPointOver f g ↔ ∃ σ : T ⟶ pullback g f, σ ≫ pullback.fst g f = 𝟙 T := by
  rw [hasPointOver_iff, ← nonempty_subtype, ← nonempty_subtype]
  exact (pointOverEquivPullbackSection f g).nonempty_congr

/-- A morphism $f : X \to S$ admits a point over $g : T \to S$ if and only if the base-changed
projection `pullback.fst g f` admits a global section (`HasGlobalSection`). -/
theorem hasPointOver_iff_hasGlobalSection_pullback_fst {f : X ⟶ S} {g : T ⟶ S} :
    HasPointOver f g ↔ HasGlobalSection (pullback.fst g f) := by
  rw [hasPointOver_iff_exists_pullback_section, hasGlobalSection_iff]

/-- Specialization from the local ring stalk to the residue field: a
$\mathrm{Spec}\,\mathcal{O}_{S,s}$-point of $f : X \to S$ restricts along
$\mathrm{Spec}\,\kappa(s) \to \mathrm{Spec}\,\mathcal{O}_{S,s}$ to a
$\mathrm{Spec}\,\kappa(s)$-point of $f$. -/
theorem HasPointOver.fromSpecResidueField_of_fromSpecStalk {f : X ⟶ S} {s : S}
    (hf : HasPointOver f (S.fromSpecStalk s)) :
    HasPointOver f (S.fromSpecResidueField s) :=
  hf.comp_left (Spec.map (S.residue s))

/-- **Canonical affine point bijection**: for commutative $R$-algebras $A$ and $B$, points
$x : \mathrm{Spec}\,B \to \mathrm{Spec}\,A$ of $\mathrm{Spec}\,A \to \mathrm{Spec}\,R$ over
$\mathrm{Spec}\,B \to \mathrm{Spec}\,R$ stand in canonical bijection with $R$-algebra homomorphisms
$A \to_R B$. -/
noncomputable def pointOverSpecAlgebraMapEquivAlgHom (R A B : Type u)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] :
    {x : Spec (.of B) ⟶ Spec (.of A) // x ≫ Spec.algebraMap R A = Spec.algebraMap R B} ≃
      (A →ₐ[R] B) :=
  (Equiv.subtypeEquivRight fun x ↦ by
    rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over]).trans
    TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom

/-- Definitional characterization of `pointOverSpecAlgebraMapEquivAlgHom` via
`TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom`. -/
lemma pointOverSpecAlgebraMapEquivAlgHom_def (R A B : Type u)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] :
    pointOverSpecAlgebraMapEquivAlgHom R A B =
      (Equiv.subtypeEquivRight fun x ↦ by
        rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over]).trans
        TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom := by rfl

/-- The inverse of `pointOverSpecAlgebraMapEquivAlgHom` applies `Spec.map` to the underlying ring
homomorphism of an $R$-algebra map. -/
@[simp]
theorem coe_pointOverSpecAlgebraMapEquivAlgHom_symm_apply {R A B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) :
    ((pointOverSpecAlgebraMapEquivAlgHom R A B).symm φ).1 =
      Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  rw [pointOverSpecAlgebraMapEquivAlgHom_def, Equiv.symm_trans_apply]
  change (TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom.symm φ).1 = _
  rw [TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply, AlgHom.toRingHom_eq_coe]

/-- Applying `Spec.map` to `pointOverSpecAlgebraMapEquivAlgHom R A B x` recovers the underlying
morphism $x : \mathrm{Spec}\,B \to \mathrm{Spec}\,A$. -/
@[simp]
theorem spec_map_pointOverSpecAlgebraMapEquivAlgHom {R A B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (x : {x : Spec (.of B) ⟶ Spec (.of A) //
      x ≫ Spec.algebraMap R A = Spec.algebraMap R B}) :
    Spec.map (CommRingCat.ofHom (pointOverSpecAlgebraMapEquivAlgHom R A B x : A →+* B)) =
      x.1 := by
  rw [← AlgHom.toRingHom_eq_coe, ← coe_pointOverSpecAlgebraMapEquivAlgHom_symm_apply,
    Equiv.symm_apply_apply]

/-- Evaluating `pointOverSpecAlgebraMapEquivAlgHom R A B x` on $a \in A$ pulls back the global
section corresponding to $a$ along `x.1.appTop`. -/
theorem pointOverSpecAlgebraMapEquivAlgHom_apply {R A B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (x : {x : Spec (.of B) ⟶ Spec (.of A) //
      x ≫ Spec.algebraMap R A = Spec.algebraMap R B}) (a : A) :
    pointOverSpecAlgebraMapEquivAlgHom R A B x a =
      (Scheme.ΓSpecIso (.of B)).hom (x.1.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) := by
  obtain ⟨φ, rfl⟩ := (pointOverSpecAlgebraMapEquivAlgHom R A B).symm.surjective x
  rw [Equiv.apply_symm_apply, coe_pointOverSpecAlgebraMapEquivAlgHom_symm_apply]
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)) a
  have h' := congrArg (Scheme.ΓSpecIso (.of B)).hom h
  simp only [CategoryTheory.comp_apply, CommRingCat.hom_ofHom, Iso.inv_hom_id_apply] at h'
  exact h'

/-- For commutative $R$-algebras $A$ and $B$, the affine morphism
$\mathrm{Spec}\,A \to \mathrm{Spec}\,R$ admits a point over
$\mathrm{Spec}\,B \to \mathrm{Spec}\,R$ if and only if there exists an $R$-algebra homomorphism
$A \to_R B$. -/
theorem hasPointOver_Spec_algebraMap_iff {R A B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] :
    HasPointOver (Spec.algebraMap R A) (Spec.algebraMap R B) ↔ Nonempty (A →ₐ[R] B) := by
  rw [hasPointOver_iff, ← nonempty_subtype]
  exact (pointOverSpecAlgebraMapEquivAlgHom R A B).nonempty_congr

/-- For a polynomial $P \in R[X]$ and a commutative $R$-algebra $B$, the affine hypersurface
$\mathrm{Spec}(R[X]/(P)) \to \mathrm{Spec}\,R$ admits a point over
$\mathrm{Spec}\,B \to \mathrm{Spec}\,R$ if and only if $P$ has a root in $B$. -/
theorem hasPointOver_Spec_algebraMap_adjoinRoot_iff {R B : Type u}
    [CommRing R] [CommRing B] [Algebra R B] (P : R[X]) :
    HasPointOver (Spec.algebraMap R (AdjoinRoot P)) (Spec.algebraMap R B) ↔
      ∃ b : B, Polynomial.aeval b P = 0 := by
  rw [hasPointOver_Spec_algebraMap_iff]
  constructor
  · rintro ⟨φ⟩
    exact ⟨φ (AdjoinRoot.root P), AdjoinRoot.aeval_algHom_eq_zero P φ⟩
  · rintro ⟨b, hb⟩
    have hb' : Polynomial.eval₂ (Algebra.ofId R B : R →+* B) b P = 0 := by
      simpa [Polynomial.aeval_def] using hb
    exact ⟨AdjoinRoot.liftAlgHom P (Algebra.ofId R B) b hb'⟩

/-- For a polynomial $P \in R[X]$ over a commutative ring $R$, the affine hypersurface
$\mathrm{Spec}(R[X]/(P)) \to \mathrm{Spec}\,R$ admits a global section over $\mathrm{Spec}\,R$ if
and only if $P$ has a root in $R$. -/
theorem hasPointOver_id_Spec_algebraMap_adjoinRoot_iff {R : Type u} [CommRing R] (P : R[X]) :
    HasPointOver (Spec.algebraMap R (AdjoinRoot P)) (𝟙 (Spec (.of R))) ↔
      ∃ r : R, Polynomial.eval r P = 0 := by
  have hid : Spec.algebraMap R R = 𝟙 (Spec (.of R)) := Spec.map_id (.of R)
  rw [← hid, hasPointOver_Spec_algebraMap_adjoinRoot_iff]
  simp

end PointOver

section FamilyLocalSolvability

variable {ι : Type*} {X Y S : Scheme.{u}} {T : ι → Scheme.{u}}

/-- A morphism $f : X \to S$ is everywhere locally solvable along an indexed family of test
morphisms $g_i : T_i \to S$ if $f$ admits a point over $g_i$ for every index $i \in \iota$. -/
def HasEverywherePointOver (f : X ⟶ S) (g : ∀ i, T i ⟶ S) : Prop :=
  ∀ i, HasPointOver f (g i)

/-- Definitional equality for `HasEverywherePointOver`. -/
lemma hasEverywherePointOver_def (f : X ⟶ S) (g : ∀ i, T i ⟶ S) :
    HasEverywherePointOver f g = ∀ i, HasPointOver f (g i) := by rfl

/-- Unfolding equivalence for `HasEverywherePointOver`. -/
@[grind =]
lemma hasEverywherePointOver_iff {f : X ⟶ S} {g : ∀ i, T i ⟶ S} :
    HasEverywherePointOver f g ↔ ∀ i, HasPointOver f (g i) := by rfl

/-- Covariant pushforward of everywhere local solvability along an $S$-morphism $h : X \to Y$ with
$h \gg f' = f$. -/
theorem HasEverywherePointOver.of_comp {f : X ⟶ S} {f' : Y ⟶ S} {g : ∀ i, T i ⟶ S}
    {h : X ⟶ Y} (hh : h ≫ f' = f) (hf : HasEverywherePointOver f g) :
    HasEverywherePointOver f' g :=
  fun i ↦ (hf i).of_comp hh

/-- A global section $s : S \to X$ of $f : X \to S$ induces points over every test family
$g_i : T_i \to S$. -/
theorem HasEverywherePointOver.of_id_section {f : X ⟶ S} (g : ∀ i, T i ⟶ S)
    (hs : ∃ s : S ⟶ X, s ≫ f = 𝟙 S) :
    HasEverywherePointOver f g := by
  intro i
  simpa using (show HasPointOver f (𝟙 S) from hs).comp_left (g i)

/-- A morphism $f : X \to S$ is cofinitely locally solvable along an indexed family of test
morphisms $g_i : T_i \to S$ if the set of indices $i \in \iota$ at which $f$ fails to admit a point
over $g_i$ is finite. -/
def HasCofinitePointOver (f : X ⟶ S) (g : ∀ i, T i ⟶ S) : Prop :=
  {i : ι | ¬ HasPointOver f (g i)}.Finite

/-- Definitional equality for `HasCofinitePointOver`. -/
lemma hasCofinitePointOver_def (f : X ⟶ S) (g : ∀ i, T i ⟶ S) :
    HasCofinitePointOver f g = {i : ι | ¬ HasPointOver f (g i)}.Finite := by rfl

/-- Unfolding equivalence for `HasCofinitePointOver`. -/
@[simp, grind =]
lemma hasCofinitePointOver_iff {f : X ⟶ S} {g : ∀ i, T i ⟶ S} :
    HasCofinitePointOver f g ↔ {i : ι | ¬ HasPointOver f (g i)}.Finite := by rfl

/-- Cofinite local solvability along $g$ is equivalent to $f$ admitting a point over $g_i$
eventually along `Filter.cofinite`. -/
theorem hasCofinitePointOver_iff_eventually_cofinite {f : X ⟶ S} {g : ∀ i, T i ⟶ S} :
    HasCofinitePointOver f g ↔ ∀ᶠ i in Filter.cofinite, HasPointOver f (g i) :=
  Filter.eventually_cofinite.symm

/-- Everywhere local solvability along a test family implies cofinite local solvability. -/
theorem HasEverywherePointOver.hasCofinitePointOver {f : X ⟶ S} {g : ∀ i, T i ⟶ S}
    (hf : HasEverywherePointOver f g) :
    HasCofinitePointOver f g := by
  rw [hasCofinitePointOver_iff]
  refine Set.Finite.subset Set.finite_empty fun i hi ↦ ?_
  exact False.elim (hi (hf i))

/-- Over a finite index type $\iota$, cofinite local solvability holds for any morphism and test
family. -/
theorem hasCofinitePointOver_of_finite [Finite ι] (f : X ⟶ S) (g : ∀ i, T i ⟶ S) :
    HasCofinitePointOver f g :=
  Set.toFinite _

/-- Covariant pushforward of cofinite local solvability along an $S$-morphism $h : X \to Y$ with
$h \gg f' = f$. -/
theorem HasCofinitePointOver.of_comp {f : X ⟶ S} {f' : Y ⟶ S} {g : ∀ i, T i ⟶ S}
    {h : X ⟶ Y} (hh : h ≫ f' = f) (hf : HasCofinitePointOver f g) :
    HasCofinitePointOver f' g :=
  hf.subset fun _ hi hfg ↦ hi (hfg.of_comp hh)

/-- If $f$ admits a point over $g_i$ for all indices outside a finite exceptional set $E$, then $f$
is cofinitely locally solvable along $g$. -/
theorem HasCofinitePointOver.of_forall_notMem_finite {f : X ⟶ S} {g : ∀ i, T i ⟶ S}
    {E : Set ι} (hE : E.Finite) (h : ∀ i ∉ E, HasPointOver f (g i)) :
    HasCofinitePointOver f g :=
  hE.subset fun i hi ↦ by_contra fun hiE ↦ hi (h i hiE)

/-- Pointwise-away-from-finite-set transfer for `HasCofinitePointOver`: if $f$ has cofinite points
along $g$, and outside a finite set $E \subseteq \iota$ solvability of $f$ over $g_i$ implies
solvability of $f'$ over $g'_i$, then $f'$ has cofinite points along $g'$. -/
theorem HasCofinitePointOver.of_cofinite_imp {f : X ⟶ S} {f' : Y ⟶ S}
    {T' : ι → Scheme.{u}} {g : ∀ i, T i ⟶ S} {g' : ∀ i, T' i ⟶ S}
    (hf : HasCofinitePointOver f g) {E : Set ι} (hE : E.Finite)
    (himp : ∀ i ∉ E, HasPointOver f (g i) → HasPointOver f' (g' i)) :
    HasCofinitePointOver f' g' := by
  refine (hf.union hE).subset fun i hi ↦ ?_
  by_cases hiE : i ∈ E
  · exact Or.inr hiE
  · exact Or.inl fun hfi ↦ hi (himp i hiE hfi)

/-- A section $s : U \to X$ of $f : X \to S$ on $U \subseteq S$ ($s \gg f = U.\iota$) induces a
$\mathrm{Spec}\,\mathcal{O}_{S,x}$-point of $f$ at every $x \in U$. -/
theorem hasPointOver_fromSpecStalk_of_open_section {f : X ⟶ S} {U : S.Opens}
    {s : U.toScheme ⟶ X} (hs : s ≫ f = U.ι) {x : S} (hx : x ∈ U) :
    HasPointOver f (S.fromSpecStalk x) :=
  ⟨U.fromSpecStalkOfMem x hx ≫ s, by rw [Category.assoc, hs, Scheme.Opens.fromSpecStalkOfMem_ι]⟩

/-- A section $s : U \to X$ of $f : X \to S$ over an open subscheme $U \subseteq S$ induces a
residue-field point $\mathrm{Spec}\,\kappa(x) \to X$ over $S$ at every $x \in U$. -/
theorem hasPointOver_fromSpecResidueField_of_open_section {f : X ⟶ S} {U : S.Opens}
    {s : U.toScheme ⟶ X} (hs : s ≫ f = U.ι) {x : S} (hx : x ∈ U) :
    HasPointOver f (S.fromSpecResidueField x) :=
  (hasPointOver_fromSpecStalk_of_open_section hs hx).fromSpecResidueField_of_fromSpecStalk

/-- **Open-section to cofinite stalk-points bridge**: if an open subscheme $U \subseteq S$ has
finite complement and $f : X \to S$ admits a section over $U$, then $f$ admits
$\mathrm{Spec}\,\mathcal{O}_{S,x}$-points at cofinitely many $x \in S$. -/
theorem hasCofinitePointOver_fromSpecStalk_of_open_section {f : X ⟶ S} {U : S.Opens}
    (hU : (U : Set S)ᶜ.Finite) {s : U.toScheme ⟶ X} (hs : s ≫ f = U.ι) :
    HasCofinitePointOver f S.fromSpecStalk :=
  HasCofinitePointOver.of_forall_notMem_finite hU fun _ hx ↦
    hasPointOver_fromSpecStalk_of_open_section hs (not_not.mp hx)

/-- **Open-section to cofinite residue-field-points bridge**: if an open subscheme $U \subseteq S$
has finite complement and $f : X \to S$ admits a section over $U$, then $f$ admits
$\mathrm{Spec}\,\kappa(x)$-points at cofinitely many $x \in S$. -/
theorem hasCofinitePointOver_fromSpecResidueField_of_open_section {f : X ⟶ S} {U : S.Opens}
    (hU : (U : Set S)ᶜ.Finite) {s : U.toScheme ⟶ X} (hs : s ≫ f = U.ι) :
    HasCofinitePointOver f S.fromSpecResidueField :=
  HasCofinitePointOver.of_forall_notMem_finite hU fun _ hx ↦
    hasPointOver_fromSpecResidueField_of_open_section hs (not_not.mp hx)

/-- If `f : X ⟶ S` has a section on `U : S.Opens` with finite complement `(U : Set S)ᶜ`, then `f`
admits stalk points $\mathrm{Spec}\,\mathcal{O}_{S,x} \to X$ at cofinitely many $x \in S$. -/
theorem HasSectionOn.hasCofinitePointOver_fromSpecStalk {f : X ⟶ S} {U : S.Opens}
    (hU : (U : Set S)ᶜ.Finite) (hf : HasSectionOn f U) :
    HasCofinitePointOver f S.fromSpecStalk := by
  obtain ⟨s, hs⟩ := (hasSectionOn_iff f U).mp hf
  exact hasCofinitePointOver_fromSpecStalk_of_open_section hU hs

/-- If `f : X ⟶ S` has a section on `U : S.Opens` with finite complement `(U : Set S)ᶜ`, then `f`
admits residue-field points $\mathrm{Spec}\,\kappa(x) \to X$ at cofinitely many $x \in S$. -/
theorem HasSectionOn.hasCofinitePointOver_fromSpecResidueField {f : X ⟶ S} {U : S.Opens}
    (hU : (U : Set S)ᶜ.Finite) (hf : HasSectionOn f U) :
    HasCofinitePointOver f S.fromSpecResidueField := by
  obtain ⟨s, hs⟩ := (hasSectionOn_iff f U).mp hf
  exact hasCofinitePointOver_fromSpecResidueField_of_open_section hU hs

end FamilyLocalSolvability

/-! ### 2. Zero-locus finiteness and cofinite nonempty opens on Dedekind spectra -/

section DedekindSpectrum

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

/-- In any Dedekind domain $R$ (including fields, where `HeightOneSpectrum R` is empty), a nonzero
element $d \in R$ belongs to only finitely many height-one prime ideals. -/
theorem finite_heightOneSpectrum_mem_asIdeal {d : R} (hd : d ≠ 0) :
    {v : IsDedekindDomain.HeightOneSpectrum R | d ∈ v.asIdeal}.Finite := by
  have hI : Ideal.span ({d} : Set R) ≠ 0 := by
    rwa [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  refine (Ideal.finite_factors hI).subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
  exact hv

/-- In any Dedekind domain $R$ (including fields), the Zariski vanishing locus $V(d) \subseteq
\mathrm{Spec}\,R$ of a nonzero element $d \in R$ is finite. -/
theorem finite_zeroLocus_singleton_of_ne_zero {d : R} (hd : d ≠ 0) :
    (PrimeSpectrum.zeroLocus ({d} : Set R)).Finite := by
  let toPrime : IsDedekindDomain.HeightOneSpectrum R → PrimeSpectrum R :=
    fun v ↦ ⟨v.asIdeal, v.isPrime⟩
  refine ((finite_heightOneSpectrum_mem_asIdeal hd).image toPrime).subset ?_
  intro p hp
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hp
  have hp_ne : p.asIdeal ≠ ⊥ := by
    intro hbot
    apply hd
    rwa [SetLike.mem_coe, hbot, Submodule.mem_bot] at hp
  exact ⟨⟨p.asIdeal, p.isPrime, hp_ne⟩, hp, rfl⟩

/-- In any Dedekind domain $R$ (including fields), the complement of a principal basic open
$D(d) \subseteq \mathrm{Spec}\,R$ for $d \ne 0$ is finite. -/
theorem finite_compl_basicOpen_of_ne_zero {d : R} (hd : d ≠ 0) :
    (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum R))ᶜ.Finite := by
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
  exact finite_zeroLocus_singleton_of_ne_zero hd

/-- Every nonempty open subscheme $U \subseteq \mathrm{Spec}\,R$ of the spectrum of a Dedekind
domain $R$ (including fields) has finite complement. -/
theorem compl_finite_of_nonempty_opens_Spec_dedekindDomain
    {U : (Spec (.of R)).Opens} (hU : Nonempty U) :
    (U : Set (Spec (.of R)))ᶜ.Finite := by
  rcases hU with ⟨⟨x, hxU⟩⟩
  let V : TopologicalSpace.Opens (PrimeSpectrum R) := U
  have hxV : (x : PrimeSpectrum R) ∈ V := hxU
  obtain ⟨_, ⟨d, rfl⟩, hxd, hdU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hxV
  have hd : d ≠ 0 := by
    intro hd0
    rw [hd0, PrimeSpectrum.basicOpen_zero] at hxd
    exact hxd
  exact (finite_compl_basicOpen_of_ne_zero hd).subset (Set.compl_subset_compl.mpr hdU)

end DedekindSpectrum

/-! ### 3. Quadratic-character cofinite $p$-adic solvability and local-global counterexample -/

section BiquadraticPolynomial

open Polynomial

/-- The degree-$6$ monic integer polynomial $(X^2 - a)(X^2 - b)(X^2 - ab) \in \mathbb{Z}[X]$ whose
local solvability at odd primes unramified in $a, b$ is governed by multiplicativity of the
quadratic character. -/
noncomputable def biquadraticProdPoly (a b : ℤ) : ℤ[X] :=
  (X ^ 2 - C a) * (X ^ 2 - C b) * (X ^ 2 - C (a * b))

/-- Definitional equality for `biquadraticProdPoly`. -/
lemma biquadraticProdPoly_def (a b : ℤ) :
    biquadraticProdPoly a b = (X ^ 2 - C a) * (X ^ 2 - C b) * (X ^ 2 - C (a * b)) := by rfl

/-- Algebra evaluation of `biquadraticProdPoly a b` at $x \in R$. -/
@[simp, grind =]
lemma aeval_biquadraticProdPoly {R : Type*} [CommRing R] [Algebra ℤ R] (x : R) (a b : ℤ) :
    aeval x (biquadraticProdPoly a b) =
      (x ^ 2 - algebraMap ℤ R a) * (x ^ 2 - algebraMap ℤ R b) *
        (x ^ 2 - algebraMap ℤ R (a * b)) := by
  simp [biquadraticProdPoly]

/-- Integer evaluation of `biquadraticProdPoly a b` at $x \in \mathbb{Z}$. -/
@[simp, grind =]
lemma eval_biquadraticProdPoly (x a b : ℤ) :
    eval x (biquadraticProdPoly a b) = (x ^ 2 - a) * (x ^ 2 - b) * (x ^ 2 - a * b) := by
  simp [biquadraticProdPoly]

private lemma aeval_X_sq_sub_C {R : Type*} [CommRing R] [Algebra ℤ R] (x : R) (c : ℤ) :
    aeval x (X ^ 2 - C c : ℤ[X]) = x ^ 2 - (c : R) := by
  rw [map_sub, map_pow, aeval_X, aeval_C, eq_intCast]

private lemma derivative_X_sq_sub_C (c : ℤ) :
    derivative (X ^ 2 - C c : ℤ[X]) = C (2 : ℤ) * X := by
  rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
  norm_num

private lemma aeval_derivative_X_sq_sub_C {R : Type*} [CommRing R] [Algebra ℤ R]
    (x : R) (c : ℤ) :
    aeval x (derivative (X ^ 2 - C c : ℤ[X])) = 2 * x := by
  rw [derivative_X_sq_sub_C, map_mul, aeval_C, aeval_X, eq_intCast, Int.cast_ofNat]

private lemma aeval_biquadraticProdPoly_eq_zero_of_factor {R : Type*} [CommRing R] [Algebra ℤ R]
    {z : R} {a b : ℤ}
    (h : aeval z (X ^ 2 - C a : ℤ[X]) = 0 ∨ aeval z (X ^ 2 - C b : ℤ[X]) = 0 ∨
      aeval z (X ^ 2 - C (a * b) : ℤ[X]) = 0) :
    aeval z (biquadraticProdPoly a b) = 0 := by
  rw [biquadraticProdPoly_def, map_mul, map_mul]
  rcases h with ha | hb | hab
  · rw [ha, zero_mul, zero_mul]
  · rw [hb, mul_zero, zero_mul]
  · rw [hab, mul_zero]

/-- **Universal mod-$p$ solvability**: for any integers $a, b \in \mathbb{Z}$ and any prime $p$,
the polynomial $(X^2 - a)(X^2 - b)(X^2 - ab)$ has a root in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_aeval_zmod_biquadraticProdPoly (a b : ℤ) (p : ℕ) [Fact p.Prime] :
    ∃ x : ZMod p, aeval x (biquadraticProdPoly a b) = 0 := by
  have hsq : IsSquare (a : ZMod p) ∨ IsSquare (b : ZMod p) ∨ IsSquare ((a * b : ℤ) : ZMod p) := by
    by_cases ha : IsSquare (a : ZMod p)
    · exact Or.inl ha
    · by_cases hb : IsSquare (b : ZMod p)
      · exact Or.inr (Or.inl hb)
      · right; right
        have ha' : legendreSym p a = -1 := (legendreSym.eq_neg_one_iff p).mpr ha
        have hb' : legendreSym p b = -1 := (legendreSym.eq_neg_one_iff p).mpr hb
        have hab' : legendreSym p (a * b) = 1 := by
          rw [legendreSym.mul, ha', hb']
          norm_num
        have hab0 : ((a * b : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          rw [(legendreSym.eq_zero_iff p (a * b)).mpr h0] at hab'
          norm_num at hab'
        exact (legendreSym.eq_one_iff p hab0).mp hab'
  rcases hsq with ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r, aeval_biquadraticProdPoly_eq_zero_of_factor <| Or.inl <| by
      rw [aeval_X_sq_sub_C, sq, ← hr, sub_self]⟩
  · exact ⟨r, aeval_biquadraticProdPoly_eq_zero_of_factor <| Or.inr <| Or.inl <| by
      rw [aeval_X_sq_sub_C, sq, ← hr, sub_self]⟩
  · exact ⟨r, aeval_biquadraticProdPoly_eq_zero_of_factor <| Or.inr <| Or.inr <| by
      rw [aeval_X_sq_sub_C, sq, ← hr, sub_self]⟩

private lemma exists_aeval_padicInt_X_sq_sub_C_of_odd_prime
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) (hsq : IsSquare (c : ZMod p)) :
    ∃ z : ℤ_[p], aeval z (X ^ 2 - C c : ℤ[X]) = 0 := by
  rcases hsq with ⟨r, hr⟩
  let a0 : ℤ := r.val
  have hr_cast : (a0 : ZMod p) = r := by simp [a0]
  have hdvd : (p : ℤ) ∣ a0 ^ 2 - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr_cast, sq, ← hr, sub_self]
  have ha0_not_dvd : ¬ (p : ℤ) ∣ a0 := by
    intro hpa
    apply hc
    have hpa2 : (p : ℤ) ∣ a0 ^ 2 := dvd_pow hpa two_ne_zero
    exact (Int.dvd_iff_dvd_of_dvd_sub hdvd).mp hpa2
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h2a0_coprime : IsCoprime (2 * a0 : ℤ) (p : ℤ) := by
    refine (hp_int.coprime_iff_not_dvd.mpr ?_).symm
    intro hp2a
    rcases hp_int.dvd_or_dvd hp2a with hp_two | hp_a0
    · have hp_le : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hp_two
      have hp_ge : 2 ≤ p := hp.out.two_le
      omega
    · exact ha0_not_dvd hp_a0
  have hval_lt : ‖aeval (a0 : ℤ_[p]) (X ^ 2 - C c : ℤ[X])‖ < 1 := by
    have hev : aeval (a0 : ℤ_[p]) (X ^ 2 - C c : ℤ[X]) = ((a0 ^ 2 - c : ℤ) : ℤ_[p]) := by
      rw [aeval_X_sq_sub_C]
      push_cast
      rfl
    rw [hev, PadicInt.norm_intCast_lt_one_iff]
    exact hdvd
  have hderiv_eq : ‖aeval (a0 : ℤ_[p]) (derivative (X ^ 2 - C c : ℤ[X]))‖ = 1 := by
    have hdev : aeval (a0 : ℤ_[p]) (derivative (X ^ 2 - C c : ℤ[X])) = ((2 * a0 : ℤ) : ℤ_[p]) := by
      rw [aeval_derivative_X_sq_sub_C]
      push_cast
      rfl
    rw [hdev, PadicInt.norm_intCast_eq_one_iff]
    exact h2a0_coprime
  have hnorm : ‖aeval (a0 : ℤ_[p]) (X ^ 2 - C c : ℤ[X])‖ <
      ‖aeval (a0 : ℤ_[p]) (derivative (X ^ 2 - C c : ℤ[X]))‖ ^ 2 := by
    rw [hderiv_eq, one_pow]
    exact hval_lt
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  exact ⟨z, hz⟩

/-- **Unramified odd-$p$ Hensel lifting**: for any integers $a, b \in \mathbb{Z}$ and any odd prime
$p$ dividing neither $a$ nor $b$, the polynomial $(X^2 - a)(X^2 - b)(X^2 - ab)$ has a root in the
$p$-adic integers $\mathbb{Z}_p$. -/
theorem exists_aeval_padicInt_biquadraticProdPoly_of_not_dvd {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    ∃ z : ℤ_[p], aeval z (biquadraticProdPoly a b) = 0 := by
  obtain ⟨x, hx⟩ := exists_aeval_zmod_biquadraticProdPoly a b p
  rw [aeval_biquadraticProdPoly, mul_eq_zero, mul_eq_zero] at hx
  simp only [eq_intCast] at hx
  rcases hx with (hxa | hxb) | hxab
  · obtain ⟨z, hz⟩ := exists_aeval_padicInt_X_sq_sub_C_of_odd_prime hp2 ha
      ⟨x, by linear_combination -hxa⟩
    exact ⟨z, aeval_biquadraticProdPoly_eq_zero_of_factor (Or.inl hz)⟩
  · obtain ⟨z, hz⟩ := exists_aeval_padicInt_X_sq_sub_C_of_odd_prime hp2 hb
      ⟨x, by linear_combination -hxb⟩
    exact ⟨z, aeval_biquadraticProdPoly_eq_zero_of_factor (Or.inr (Or.inl hz))⟩
  · have hab : ¬ (p : ℤ) ∣ a * b := fun h ↦
      ((Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_or_dvd h).elim ha hb
    obtain ⟨z, hz⟩ := exists_aeval_padicInt_X_sq_sub_C_of_odd_prime hp2 hab
      ⟨x, by linear_combination -hxab⟩
    exact ⟨z, aeval_biquadraticProdPoly_eq_zero_of_factor (Or.inr (Or.inr hz))⟩

/-- **Cofinite $p$-adic solvability**: for nonzero integers $a, b \in \mathbb{Z}$, the set of
primes $p$ at which $(X^2 - a)(X^2 - b)(X^2 - ab)$ fails to have a root in $\mathbb{Z}_p$ is
finite (contained in $\{2\} \cup \mathrm{primeFactors}(|a|) \cup \mathrm{primeFactors}(|b|)$). -/
theorem finite_not_exists_aeval_padicInt_biquadraticProdPoly {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    {p : ℕ | ∃ hp : Fact p.Prime,
      ¬ ∃ z : @PadicInt p hp, aeval z (biquadraticProdPoly a b) = 0}.Finite := by
  let S : Finset ℕ := {2} ∪ a.natAbs.primeFactors ∪ b.natAbs.primeFactors
  refine S.finite_toSet.subset fun p hp ↦ ?_
  rcases hp with ⟨hp_fact, hno⟩
  simp only [S, Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff,
    Finset.mem_coe, Nat.mem_primeFactors, ne_eq, Int.natAbs_eq_zero]
  by_cases hp2 : p = 2
  · exact Or.inl (Or.inl hp2)
  · by_cases hpa : (p : ℤ) ∣ a
    · exact Or.inl (Or.inr ⟨hp_fact.out, Int.natCast_dvd.mp hpa, ha⟩)
    · by_cases hpb : (p : ℤ) ∣ b
      · exact Or.inr ⟨hp_fact.out, Int.natCast_dvd.mp hpb, hb⟩
      · exact False.elim (hno (@exists_aeval_padicInt_biquadraticProdPoly_of_not_dvd
          a b p hp_fact hp2 hpa hpb))

/-- Real solvability of $(X^2 - 2)(X^2 - 17)(X^2 - 34)$ witnessed by $\sqrt{2} \in \mathbb{R}$. -/
theorem exists_aeval_real_biquadraticProdPoly_two_seventeen :
    ∃ x : ℝ, aeval x (biquadraticProdPoly 2 17) = 0 := by
  refine ⟨Real.sqrt 2, ?_⟩
  rw [aeval_biquadraticProdPoly]
  simp only [eq_intCast]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private lemma exists_aeval_padicInt_two_X_sq_sub_seventeen
    {p : ℕ} [Fact p.Prime] (hp2 : p = 2) :
    ∃ z : ℤ_[p], aeval z (X ^ 2 - C 17 : ℤ[X]) = 0 := by
  subst hp2
  have hval : ‖aeval (1 : ℤ_[2]) (X ^ 2 - C 17 : ℤ[X])‖ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
    have hev : aeval (1 : ℤ_[2]) (X ^ 2 - C 17 : ℤ[X]) = ((-16 : ℤ) : ℤ_[2]) := by
      rw [aeval_X_sq_sub_C]
      norm_num
    rw [hev]
    exact (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := -16) (n := 4)).mpr (by decide)
  have hderiv : ‖aeval (1 : ℤ_[2]) (derivative (X ^ 2 - C 17 : ℤ[X]))‖ = (2 : ℝ)⁻¹ := by
    have hdev : aeval (1 : ℤ_[2]) (derivative (X ^ 2 - C 17 : ℤ[X])) = (2 : ℤ_[2]) := by
      rw [aeval_derivative_X_sq_sub_C, mul_one]
    rw [hdev]
    exact PadicInt.norm_p (p := 2)
  have hnorm : ‖aeval (1 : ℤ_[2]) (X ^ 2 - C 17 : ℤ[X])‖ <
      ‖aeval (1 : ℤ_[2]) (derivative (X ^ 2 - C 17 : ℤ[X]))‖ ^ 2 := by
    rw [hderiv]
    exact lt_of_le_of_lt hval (by norm_num)
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  exact ⟨z, hz⟩

private lemma exists_aeval_padicInt_seventeen_X_sq_sub_two
    {p : ℕ} [Fact p.Prime] (hp17 : p = 17) :
    ∃ z : ℤ_[p], aeval z (X ^ 2 - C 2 : ℤ[X]) = 0 := by
  subst hp17
  have hsq : IsSquare ((2 : ℤ) : ZMod 17) :=
    ⟨6, (ZMod.intCast_eq_intCast_iff_dvd_sub 2 36 17).mpr (by decide)⟩
  exact exists_aeval_padicInt_X_sq_sub_C_of_odd_prime (by decide) (by decide) hsq

/-- **Everywhere $p$-adic integral solvability at $(2, 17)$**: for every prime $p$, the polynomial
$(X^2 - 2)(X^2 - 17)(X^2 - 34)$ has a root in $\mathbb{Z}_p$ ($p = 2$ via $X^2 - 17$ at $a = 1$,
$p = 17$ via $X^2 - 2$ at $a = 6$, and $p \notin \{2, 17\}$ via quadratic-character Hensel
lifting). -/
theorem exists_aeval_padicInt_biquadraticProdPoly_two_seventeen (p : ℕ) [Fact p.Prime] :
    ∃ z : ℤ_[p], aeval z (biquadraticProdPoly 2 17) = 0 := by
  by_cases hp2 : p = 2
  · obtain ⟨z, hz⟩ := exists_aeval_padicInt_two_X_sq_sub_seventeen hp2
    exact ⟨z, aeval_biquadraticProdPoly_eq_zero_of_factor (Or.inr (Or.inl hz))⟩
  · by_cases hp17 : p = 17
    · obtain ⟨z, hz⟩ := exists_aeval_padicInt_seventeen_X_sq_sub_two hp17
      exact ⟨z, aeval_biquadraticProdPoly_eq_zero_of_factor (Or.inl hz)⟩
    · refine exists_aeval_padicInt_biquadraticProdPoly_of_not_dvd hp2 ?_ ?_
      · intro hp_dvd
        have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hp_dvd
        have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
        omega
      · intro hp_dvd
        have hp_nat : p ∣ 17 := Int.natCast_dvd_natCast.mp hp_dvd
        rcases (Nat.dvd_prime (by decide)).mp hp_nat with hp1 | hp17'
        · exact (Fact.out : p.Prime).ne_one hp1
        · exact hp17 hp17'

/-- Everywhere $\mathbb{Q}_p$-solvability of $(X^2 - 2)(X^2 - 17)(X^2 - 34)$ for all primes $p$. -/
theorem exists_aeval_padic_biquadraticProdPoly_two_seventeen (p : ℕ) [Fact p.Prime] :
    ∃ z : ℚ_[p], aeval z (biquadraticProdPoly 2 17) = 0 := by
  obtain ⟨z, hz⟩ := exists_aeval_padicInt_biquadraticProdPoly_two_seventeen p
  refine ⟨z, ?_⟩
  have h := congrArg (IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p]) hz
  rwa [map_zero, ← aeval_algHom_apply] at h

private lemma not_exists_int_sq_eq_of_mem_two_seventeen_thirtyfour {c : ℤ}
    (hc : c = 2 ∨ c = 17 ∨ c = 34) : ¬ ∃ n : ℤ, n ^ 2 = c := by
  rintro ⟨n, hn⟩
  have habs : n.natAbs ^ 2 = c.toNat := by
    zify
    have hc0 : 0 ≤ c := by omega
    rw [Int.toNat_of_nonneg hc0, sq_abs]
    exact hn
  have hle : n.natAbs < 6 := by
    nlinarith [show c.toNat ≤ 34 by omega]
  interval_cases m : n.natAbs <;> omega

/-- **Absence of integral roots at $(2, 17)$**: $(X^2 - 2)(X^2 - 17)(X^2 - 34)$ has no root in
$\mathbb{Z}$. -/
theorem not_exists_eval_int_biquadraticProdPoly_two_seventeen :
    ¬ ∃ n : ℤ, eval n (biquadraticProdPoly 2 17) = 0 := by
  rintro ⟨n, hn⟩
  rw [eval_biquadraticProdPoly, mul_eq_zero, mul_eq_zero] at hn
  rcases hn with (h2 | h17) | h34
  · exact not_exists_int_sq_eq_of_mem_two_seventeen_thirtyfour (Or.inl rfl)
      ⟨n, sub_eq_zero.mp h2⟩
  · exact not_exists_int_sq_eq_of_mem_two_seventeen_thirtyfour (Or.inr (Or.inl rfl))
      ⟨n, sub_eq_zero.mp h17⟩
  · exact not_exists_int_sq_eq_of_mem_two_seventeen_thirtyfour (Or.inr (Or.inr rfl))
      ⟨n, by omega⟩

/-- **Absence of rational roots at $(2, 17)$**: $(X^2 - 2)(X^2 - 17)(X^2 - 34)$ has no root in
$\mathbb{Q}$. -/
theorem not_exists_aeval_rat_biquadraticProdPoly_two_seventeen :
    ¬ ∃ q : ℚ, aeval q (biquadraticProdPoly 2 17) = 0 := by
  rintro ⟨q, hq⟩
  have hmonic : (biquadraticProdPoly 2 17).Monic := by
    rw [biquadraticProdPoly_def]
    exact ((monic_X_pow_sub_C 2 two_ne_zero).mul (monic_X_pow_sub_C 17 two_ne_zero)).mul
      (monic_X_pow_sub_C (2 * 17) two_ne_zero)
  obtain ⟨n, rfl⟩ := isInteger_of_is_root_of_monic hmonic hq
  apply not_exists_eval_int_biquadraticProdPoly_two_seventeen
  refine ⟨n, ?_⟩
  have hq' : (algebraMap ℤ ℚ) (eval n (biquadraticProdPoly 2 17)) = 0 := by
    rwa [aeval_algebraMap_apply] at hq
  exact Int.cast_eq_zero.mp hq'

end BiquadraticPolynomial

/-! ### 4. Scheme-level everywhere-local non-global consequences -/

section BiquadraticScheme

/-- The affine $\mathbb{Z}$-scheme $\mathrm{Spec}(\mathbb{Z}[X]/((X^2 - 2)(X^2 - 17)(X^2 - 34)))$
admits an $\mathbb{R}$-point over $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem hasPointOver_biquadratic_two_seventeen_real :
    HasPointOver (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
      (Spec.algebraMap ℤ ℝ) :=
  (hasPointOver_Spec_algebraMap_adjoinRoot_iff _).mpr
    exists_aeval_real_biquadraticProdPoly_two_seventeen

/-- For every prime $p$, the affine $\mathbb{Z}$-scheme
$\mathrm{Spec}(\mathbb{Z}[X]/((X^2 - 2)(X^2 - 17)(X^2 - 34)))$ admits a $\mathbb{Z}_p$-point over
$\mathrm{Spec}\,\mathbb{Z}$. -/
theorem hasPointOver_biquadratic_two_seventeen_padicInt (p : ℕ) [Fact p.Prime] :
    HasPointOver (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
      (Spec.algebraMap ℤ ℤ_[p]) :=
  (hasPointOver_Spec_algebraMap_adjoinRoot_iff _).mpr
    (exists_aeval_padicInt_biquadraticProdPoly_two_seventeen p)

/-- For every prime $p$, the affine $\mathbb{Z}$-scheme
$\mathrm{Spec}(\mathbb{Z}[X]/((X^2 - 2)(X^2 - 17)(X^2 - 34)))$ admits a $\mathbb{Q}_p$-point over
$\mathrm{Spec}\,\mathbb{Z}$. -/
theorem hasPointOver_biquadratic_two_seventeen_padic (p : ℕ) [Fact p.Prime] :
    HasPointOver (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
      (Spec.algebraMap ℤ ℚ_[p]) :=
  (hasPointOver_Spec_algebraMap_adjoinRoot_iff _).mpr
    (exists_aeval_padic_biquadraticProdPoly_two_seventeen p)

/-- For every prime $p$, the affine $\mathbb{Z}$-scheme
$\mathrm{Spec}(\mathbb{Z}[X]/((X^2 - 2)(X^2 - 17)(X^2 - 34)))$ admits a
$\mathbb{Z}/p\mathbb{Z}$-point over $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem hasPointOver_biquadratic_two_seventeen_zmod (p : ℕ) [Fact p.Prime] :
    HasPointOver (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
      (Spec.algebraMap ℤ (ZMod p)) :=
  (hasPointOver_Spec_algebraMap_adjoinRoot_iff _).mpr
    (exists_aeval_zmod_biquadraticProdPoly 2 17 p)

/-- Despite having points over $\mathbb{R}$, $\mathbb{Z}_p$, $\mathbb{Q}_p$, and $\mathbb{F}_p$ for
every prime $p$, the affine $\mathbb{Z}$-scheme
$\mathrm{Spec}(\mathbb{Z}[X]/((X^2 - 2)(X^2 - 17)(X^2 - 34)))$ admits no $\mathbb{Q}$-point over
$\mathrm{Spec}\,\mathbb{Z}$. -/
theorem not_hasPointOver_biquadratic_two_seventeen_rat :
    ¬ HasPointOver (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
      (Spec.algebraMap ℤ ℚ) := by
  rw [hasPointOver_Spec_algebraMap_adjoinRoot_iff]
  exact not_exists_aeval_rat_biquadraticProdPoly_two_seventeen

/-- Despite having points over $\mathbb{R}$ and $\mathbb{Z}_p$ for every prime $p$, the affine
$\mathbb{Z}$-scheme $\mathrm{Spec}(\mathbb{Z}[X]/((X^2 - 2)(X^2 - 17)(X^2 - 34)))$ admits no global
section over $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem not_hasPointOver_biquadratic_two_seventeen_id :
    ¬ HasPointOver (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
      (𝟙 (Spec (.of ℤ))) := by
  rw [hasPointOver_id_Spec_algebraMap_adjoinRoot_iff]
  exact not_exists_eval_int_biquadraticProdPoly_two_seventeen

/-- Despite admitting $\mathbb{R}$-, $\mathbb{Z}_p$-, $\mathbb{Q}_p$-, and $\mathbb{F}_p$-points for
every prime $p$, $\mathrm{Spec}(\mathbb{Z}[X]/(P_{2,17}(X)))$ admits no dense-open section. -/
theorem not_hasDenseOpenSection_biquadratic_two_seventeen :
    ¬ HasDenseOpenSection
      (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17))) := by
  have : IsDomain (CommRingCat.of ℤ) := inferInstanceAs (IsDomain ℤ)
  have : IsIntegral (Spec (.of ℤ)) := (affine_isIntegral_iff (.of ℤ)).mpr inferInstance
  intro hdense
  obtain ⟨U, ⟨⟨x, hxU⟩⟩, hUs⟩ := (hasDenseOpenSection_iff_exists_nonempty _).mp hdense
  let V : TopologicalSpace.Opens (PrimeSpectrum ℤ) := U
  have hxV : (x : PrimeSpectrum ℤ) ∈ V := hxU
  obtain ⟨_, ⟨d, rfl⟩, hxd, hdU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hxV
  have hd : d ≠ 0 := by
    rintro rfl
    rw [PrimeSpectrum.basicOpen_zero] at hxd
    exact hxd
  obtain ⟨φ⟩ := (hasSectionOn_basicOpen_Spec_algebraMap_iff d).mp (hUs.mono hdU)
  have hu : IsUnit (algebraMap ℤ ℚ d) :=
    isUnit_iff_ne_zero.mpr (by rw [eq_intCast]; exact Int.cast_ne_zero.mpr hd)
  let ψ : Localization.Away d →ₐ[ℤ] ℚ :=
    { IsLocalization.Away.lift d hu with
      commutes' := IsLocalization.Away.lift_eq d hu }
  exact not_hasPointOver_biquadratic_two_seventeen_rat
    ((hasPointOver_Spec_algebraMap_iff (R := ℤ)).mpr ⟨ψ.comp φ⟩)

/-- Despite admitting $\mathbb{R}$-, $\mathbb{Z}_p$-, $\mathbb{Q}_p$-, and $\mathbb{F}_p$-points for
every prime $p$, $\mathrm{Spec}(\mathbb{Z}[X]/(P_{2,17}(X)))$ admits no almost-global section. -/
theorem not_hasAlmostGlobalSection_biquadratic_two_seventeen :
    ¬ HasAlmostGlobalSection
      (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17))) :=
  fun h ↦ not_hasDenseOpenSection_biquadratic_two_seventeen h.hasDenseOpenSection

/-- Despite admitting $\mathbb{R}$-, $\mathbb{Z}_p$-, $\mathbb{Q}_p$-, and $\mathbb{F}_p$-points for
every prime $p$, $\mathrm{Spec}(\mathbb{Z}[X]/(P_{2,17}(X)))$ admits no global section. -/
theorem not_hasGlobalSection_biquadratic_two_seventeen :
    ¬ HasGlobalSection
      (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17))) :=
  fun h ↦ not_hasPointOver_biquadratic_two_seventeen_id (hasPointOver_id_iff_hasGlobalSection.mpr h)

/-- Indexed across all primes $p : \{p : \mathbb{N} // p.\mathrm{Prime}\}$, the biquadratic
$\mathbb{Z}$-scheme at $(2, 17)$ satisfies `HasEverywherePointOver` along the family of $p$-adic
integer test morphisms $\mathrm{Spec}\,\mathbb{Z}_p \to \mathrm{Spec}\,\mathbb{Z}$. -/
theorem hasEverywherePointOver_biquadratic_two_seventeen_padicInt :
    HasEverywherePointOver (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
      (fun p : {p : ℕ // p.Prime} ↦
        let hp : Fact p.1.Prime := ⟨p.2⟩
        Spec.algebraMap ℤ (@PadicInt p.1 hp)) :=
  fun p ↦
    let hp : Fact p.1.Prime := ⟨p.2⟩
    @hasPointOver_biquadratic_two_seventeen_padicInt p.1 hp

/-- Indexed across all primes $p : \{p : \mathbb{N} // p.\mathrm{Prime}\}$, the biquadratic
$\mathbb{Z}$-scheme at $(2, 17)$ satisfies `HasCofinitePointOver` along the family of $p$-adic
integer test morphisms $\mathrm{Spec}\,\mathbb{Z}_p \to \mathrm{Spec}\,\mathbb{Z}$. -/
theorem hasCofinitePointOver_biquadratic_two_seventeen_padicInt :
    HasCofinitePointOver (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
      (fun p : {p : ℕ // p.Prime} ↦
        let hp : Fact p.1.Prime := ⟨p.2⟩
        Spec.algebraMap ℤ (@PadicInt p.1 hp)) :=
  hasEverywherePointOver_biquadratic_two_seventeen_padicInt.hasCofinitePointOver

/-- Non-tautology witness for `HasEverywherePointOver` on an infinite index set: the biquadratic
$\mathbb{Z}$-scheme at $(2, 17)$ fails `HasEverywherePointOver` along the $\mathbb{N}$-indexed
constant family $\mathrm{Spec}\,\mathbb{Q} \to \mathrm{Spec}\,\mathbb{Z}$. -/
theorem not_hasEverywherePointOver_biquadratic_two_seventeen_const_rat :
    ¬ HasEverywherePointOver (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
        (Function.const ℕ (Spec.algebraMap ℤ ℚ)) :=
  fun h ↦ not_hasPointOver_biquadratic_two_seventeen_rat (h 0)

/-- Non-tautology witness for `HasCofinitePointOver` on $\mathbb{N}$: the biquadratic
$\mathbb{Z}$-scheme at $(2, 17)$ fails `HasCofinitePointOver` along the $\mathbb{N}$-indexed
constant family $\mathrm{Spec}\,\mathbb{Q} \to \mathrm{Spec}\,\mathbb{Z}$. -/
theorem not_hasCofinitePointOver_biquadratic_two_seventeen_nat_rat :
    ¬ HasCofinitePointOver (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
        (Function.const ℕ (Spec.algebraMap ℤ ℚ)) := by
  rw [hasCofinitePointOver_iff]
  intro hfin
  have huniv : {n : ℕ | ¬ HasPointOver
      (Spec.algebraMap ℤ (AdjoinRoot (biquadraticProdPoly 2 17)))
        (Function.const ℕ (Spec.algebraMap ℤ ℚ) n)} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ not_hasPointOver_biquadratic_two_seventeen_rat
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

end BiquadraticScheme

end PaperLib.AlgebraicGeometry.Morphisms
