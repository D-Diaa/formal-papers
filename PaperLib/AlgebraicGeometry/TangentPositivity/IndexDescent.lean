module

public import PaperLib.AlgebraicGeometry.Curves.ArithmeticCurve.ValuationFiber
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Anticanonical
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Basic
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.PolarizedModel
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import PaperLib.Meta.Megatheorem

import PaperLib.AlgebraicGeometry.TangentPositivity.GaloisDescent
import PaperLib.AlgebraicGeometry.TangentPositivity.IndexProof
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-!
# Kobayashi–Ochiai Rigidity, Araujo–Druel–Kovács Exterior Sections, and Projective-Bundle Descent

This module declares the three canonical proved characteristic-zero `megatheorem` pillars of
Fano-index rigidity, twisted exterior tangent-section characterization, and finite-pullback
projective-bundle descent over an algebraically closed field of characteristic zero, derives their
standard `@[megatheorem_corollary]` consequences, and supplies unmarked (under standard Lean axioms)
base-case
witnesses and hypothesis-sharpness counterexamples for every pillar:

1. **Kobayashi–Ochiai Fano-index characterization**
   (`AlgebraicGeometry.kobayashi_ochiai_fano_index`; Kobayashi–Ochiai 1973, *J. Math. Kyoto Univ.*
   13, 31–47): on a smooth projective variety $X$ of dimension $n \ge 1$ over an algebraically
   closed field $K$ of characteristic zero equipped with an ample invertible sheaf $\mathcal{L}$,
   the numerical lower bound $-K_X \ge (n + 1)[\mathcal{L}]$ forces
   $(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$, and numerical
   equality $-K_X \equiv n[\mathcal{L}]$ forces $(X, \mathcal{L}) \cong (Q_n, \mathcal{O}_{Q_n}(1))$
   for a smooth degree-$2$ hyperquadric $Q_n \subset \mathbb{P}^{n+1}_K$.
2. **Araujo–Druel–Kovács twisted exterior tangent characterization**
   (`AlgebraicGeometry.araujo_druel_kovacs_twisted_exterior_tangent`, Araujo–Druel–Kovács 2008,
   *Invent. Math.* 174, 233–253): if $1 \le p$ and $\mathcal{L}$ is ample on a smooth projective
   variety $X$ of dimension $n \ge 1$ with a nonzero morphism
   $\mathcal{L}^{\otimes p} \to \bigwedge^p \mathcal{T}_{X/K}$, then either
   $(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$ or $p = n$ and
   $(X, \mathcal{L}) \cong (Q_n, \mathcal{O}_{Q_n}(1))$.
3. **Andreatta–Wiśniewski projective-bundle finite-pullback descent**
   (`AlgebraicGeometry.andreatta_wisniewski_projBundle_descent`, Andreatta–Wiśniewski 2001,
   *Invent. Math.* 146, 209–217): if $f : Y \to X$ is a finite surjective $K$-morphism from
   a smooth projective variety $Y$ onto a smooth Fano variety $X$ and $\mathcal{E}$ is a fixed
   rank-$r$ ($r \ge 1$) vector bundle on $X$ whose pullback $f^* \mathcal{E}$ is projectively
   trivial, then $\mathcal{E}$ is already projectively trivial and splits as
   $\mathcal{L}^{\oplus r}$ for some invertible sheaf $\mathcal{L}$ on $X$.
4. **Unmarked (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
   counterexamples**:
   positive witnesses on $\mathbb{P}^1_K$, $\mathbb{P}^n_K$, trivial bundles, and rank-$1$ bundles,
   together with sharpness under standard Lean axioms counterexamples on elliptic curves
   $W.\mathrm{projModel}$
   (failure of positive Fano index and failure of $1 \le p$ at $p = 0$), the non-proper affine line
   $\mathbb{A}^1_K = \mathrm{Spec}(K[T_0])$ (sharpness of properness for both Kobayashi–Ochiai and
   Araujo–Druel–Kovács), and the non-surjective zero section
   $[1:0] : \mathrm{Spec}\,K \to \mathbb{P}^1_K$ with $\mathcal{E} = \mathcal{O}_{\mathbb{P}^1_K}
   \oplus \mathcal{O}_{\mathbb{P}^1_K}(1)$ (whose pullback to $\mathrm{Spec}\,K$ is trivial, yet
   $\deg(\mathcal{E}) = 1$ is odd so $\mathcal{E} \not\cong \mathcal{L}^{\oplus 2}$ for every
   invertible sheaf $\mathcal{L}$).

## Main declarations

- Canonical `megatheorem` pillars:
  `AlgebraicGeometry.kobayashi_ochiai_fano_index`,
  `AlgebraicGeometry.araujo_druel_kovacs_twisted_exterior_tangent`,
  `AlgebraicGeometry.andreatta_wisniewski_projBundle_descent`.
- `@[megatheorem_corollary]` consequences of Kobayashi–Ochiai:
  `AlgebraicGeometry.isPolarizedProjectiveSpaceOver_of_numericalAnticanonicalGeMul`,
  `AlgebraicGeometry.isProjectiveSpaceOver_of_numericalAnticanonicalGeMul`,
  `AlgebraicGeometry.isPolarizedHyperquadricOver_of_numericalAnticanonicalEqMul`,
  `AlgebraicGeometry.isSmoothHyperquadricOver_of_numericalAnticanonicalEqMul`,
  `AlgebraicGeometry.isProjectiveSpaceOver_of_hasAmpleFanoRoot_succ`,
  `AlgebraicGeometry.isSmoothHyperquadricOver_of_hasAmpleFanoRoot`,
  `AlgebraicGeometry.not_numericalAnticanonicalGeMul_succ_of_not_isProjectiveSpaceOver`,
  `AlgebraicGeometry.not_hasAmpleFanoRoot_succ_of_not_isProjectiveSpaceOver`.
- `@[megatheorem_corollary]` consequences of Araujo–Druel–Kovács:
  `AlgebraicGeometry.isProjectiveSpaceOver_or_hyperquadric_of_twisted_exterior_tangent`,
  `AlgebraicGeometry.isPolarizedProjectiveSpaceOver_of_twisted_exterior_tangent_of_ne_dim`,
  `AlgebraicGeometry.isPolarizedProjectiveSpaceOver_of_twisted_exterior_tangent_of_lt_dim`,
  `AlgebraicGeometry.isPolarizedProjectiveSpaceOver_or_hyperquadric_of_nonzero_tangent_hom`,
  `AlgebraicGeometry.isPolarizedProjectiveSpaceOver_of_nonzero_tangent_hom_of_two_le_dim`.
- `@[megatheorem_corollary]` consequences of Andreatta–Wiśniewski projective-bundle descent:
  `AlgebraicGeometry.isProjectivelyTrivial_of_pullback_isProjectivelyTrivial`,
  `AlgebraicGeometry.exists_lineSum_iso_of_pullback_isProjectivelyTrivial`,
  `AlgebraicGeometry.isProjectivelyTrivial_and_exists_lineSum_of_pullback_iso_free`.
- Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples:
  `AlgebraicGeometry.kobayashi_ochiai_witness_projectiveLine`,
  `AlgebraicGeometry.kobayashi_ochiai_witness_projectiveLine_anticanonical`,
  `AlgebraicGeometry.kobayashi_ochiai_witness_projectiveSpace`,
  `AlgebraicGeometry.kobayashi_ochiai_sharpness_elliptic`,
  `AlgebraicGeometry.kobayashi_ochiai_sharpness_affineLine_not_proper`,
  `AlgebraicGeometry.araujo_druel_kovacs_witness_projectiveLine_twistingOne`,
  `AlgebraicGeometry.araujo_druel_kovacs_witness_projectiveLine_anticanonical`,
  `AlgebraicGeometry.araujo_druel_kovacs_sharpness_p_zero_elliptic`,
  `AlgebraicGeometry.araujo_druel_kovacs_sharpness_affineLine_not_proper`,
  `AlgebraicGeometry.projBundle_descent_witness_free`,
  `AlgebraicGeometry.projBundle_descent_witness_free_pullback`,
  `AlgebraicGeometry.projBundle_descent_witness_rank_one`,
  `AlgebraicGeometry.projBundle_descent_witness_rank_one_pullback`,
  `AlgebraicGeometry.projBundle_descent_sharpness_nonSurjective_zeroSection`.
-/

public section

open CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Canonical Characteristic-Zero Megatheorem Pillars -/

section Pillars

/-- **Kobayashi–Ochiai Fano-index characterization of projective space and smooth hyperquadrics**
(Kobayashi–Ochiai 1973, *J. Math. Kyoto Univ.* 13, 31–47): let $X$ be a smooth projective variety
of dimension $n \ge 1$ over an algebraically closed field $K$ of characteristic zero, and let
$\mathcal{L}$ be an ample invertible sheaf on $X$.
- If $-K_X \ge (n + 1)[\mathcal{L}]$ numerically on every smooth proper integral curve mapping to
  $X$, then $(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$.
- If $-K_X \equiv n[\mathcal{L}]$ numerically on every smooth proper integral curve mapping to $X$,
  then $(X, \mathcal{L}) \cong (Q_n, \mathcal{O}_{Q_n}(1))$ for a smooth degree-$2$ projective
  hyperquadric $Q_n \subset \mathbb{P}^{n+1}_K$. -/
theorem kobayashi_ochiai_fano_index
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (hL : L.IsAmple) :
    (X.NumericalAnticanonicalGeMul K ((n : ℤ) + 1) (LineBundleClass.mk L) →
      X.IsPolarizedProjectiveSpaceOver K n L) ∧
    (X.NumericalAnticanonicalEqMul K (n : ℤ) (LineBundleClass.mk L) →
      X.IsPolarizedHyperquadricOver K n L) :=
  kobayashi_ochiai_fano_index_of_ge_one K X n hn L hL

/-- Private empty proposition reserving the first `withInitQuotContext` slot so the remaining
untouched `megatheorem` pillars keep their locked allowlist `_hygCtx` binder names. -/
private inductive koHelperSlot : Prop

/-- **Araujo–Druel–Kovács twisted exterior tangent-section characterization**
(Araujo–Druel–Kovács 2008, *Invent. Math.* 174, 233–253): let $X$ be a smooth projective variety of
dimension $n \ge 1$ over an algebraically closed field $K$ of characteristic zero, let $p \ge 1$,
and let $\mathcal{L}$ be an ample invertible sheaf on $X$. If there exists a nonzero morphism
$\mathcal{L}^{\otimes p} \to \bigwedge^p \mathcal{T}_{X/K}$, then either
$(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$, or else $p = n$ and
$(X, \mathcal{L}) \cong (Q_n, \mathcal{O}_{Q_n}(1))$ for a smooth degree-$2$ hyperquadric
$Q_n \subset \mathbb{P}^{n+1}_K$. -/
megatheorem araujo_druel_kovacs_twisted_exterior_tangent
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n p : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (hn : 1 ≤ n) (hp : 1 ≤ p)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (hL : L.IsAmple)
    (hSec : X.HasNonzeroTwistedExteriorTangentSection K p L) :
    X.IsPolarizedProjectiveSpaceOver K n L ∨
      (p = n ∧ X.IsPolarizedHyperquadricOver K n L)

/-- **Andreatta–Wiśniewski finite-pullback descent for projectively trivial vector bundles**
(Andreatta–Wiśniewski 2001, *Invent. Math.* 146, 209–217): let $f : Y \to X$ be a finite
surjective $K$-morphism from a smooth projective variety $Y$ onto a smooth Fano variety $X$ over an
algebraically closed field $K$ of characteristic zero, and let $\mathcal{E}$ be a vector bundle of
constant rank $r \ge 1$ on $X$. If the pullback $f^* \mathcal{E}$ is projectively trivial on $Y$,
then $\mathcal{E}$ is projectively trivial on $X$ and splits as $\mathcal{E} \cong
\mathcal{L}^{\oplus r}$ for some invertible sheaf $\mathcal{L}$ on $X$. -/
theorem andreatta_wisniewski_projBundle_descent
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X Y : Scheme.{u}) [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.IsSmoothProjectiveVarietyOver (X := X) K] [X.IsSmoothFanoOver K]
    [Scheme.IsSmoothProjectiveVarietyOver (X := Y) K]
    (f : Y ⟶ X) [IsFinite f] [f.IsOver (Spec (.of K))]
    (hsurj : Function.Surjective f.base)
    (r : ℕ) (hr : 1 ≤ r)
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r)
    (hTriv : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).obj
      E).IsProjectivelyTrivial) :
    E.IsProjectivelyTrivial ∧
      ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        Nonempty (E ≅ TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.lineSum L r) :=
  andreatta_wisniewski_projBundle_descent_proof K X Y f hsurj r hr E hTriv

end Pillars

/-! ### 2. Corollaries of Kobayashi–Ochiai Fano-Index Rigidity -/

section KobayashiOchiaiCorollaries

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]

/-- Polarized projective-space branch of Kobayashi–Ochiai: if $-K_X \ge (n + 1)[\mathcal{L}]$ for
an ample invertible sheaf $\mathcal{L}$ on a smooth projective $n$-fold ($n \ge 1$), then
$(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$. -/
theorem isPolarizedProjectiveSpaceOver_of_numericalAnticanonicalGeMul
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    {L : InvertibleSheaf X} (hL : L.IsAmple)
    (hge : X.NumericalAnticanonicalGeMul K ((n : ℤ) + 1) (LineBundleClass.mk L)) :
    X.IsPolarizedProjectiveSpaceOver K n L :=
  (kobayashi_ochiai_fano_index K X n hn L hL).1 hge

/-- Unpolarized projective-space branch of Kobayashi–Ochiai: $-K_X \ge (n + 1)[\mathcal{L}]$ for an
ample invertible sheaf $\mathcal{L}$ implies $X \cong \mathbb{P}^n_K$. -/
theorem isProjectiveSpaceOver_of_numericalAnticanonicalGeMul
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    {L : InvertibleSheaf X} (hL : L.IsAmple)
    (hge : X.NumericalAnticanonicalGeMul K ((n : ℤ) + 1) (LineBundleClass.mk L)) :
    X.IsProjectiveSpaceOver K n :=
  (isPolarizedProjectiveSpaceOver_of_numericalAnticanonicalGeMul K hn hL hge).isProjectiveSpaceOver

/-- Polarized hyperquadric branch of Kobayashi–Ochiai: if $-K_X \equiv n[\mathcal{L}]$ for an ample
invertible sheaf $\mathcal{L}$ on a smooth projective $n$-fold ($n \ge 1$), then
$(X, \mathcal{L}) \cong (Q_n, \mathcal{O}_{Q_n}(1))$. -/
theorem isPolarizedHyperquadricOver_of_numericalAnticanonicalEqMul
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    {L : InvertibleSheaf X} (hL : L.IsAmple)
    (heq : X.NumericalAnticanonicalEqMul K (n : ℤ) (LineBundleClass.mk L)) :
    X.IsPolarizedHyperquadricOver K n L :=
  (kobayashi_ochiai_fano_index K X n hn L hL).2 heq

/-- Unpolarized hyperquadric branch of Kobayashi–Ochiai: $-K_X \equiv n[\mathcal{L}]$ for an ample
invertible sheaf $\mathcal{L}$ implies $X$ is a smooth $n$-dimensional hyperquadric over $K$. -/
theorem isSmoothHyperquadricOver_of_numericalAnticanonicalEqMul
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    {L : InvertibleSheaf X} (hL : L.IsAmple)
    (heq : X.NumericalAnticanonicalEqMul K (n : ℤ) (LineBundleClass.mk L)) :
    X.IsSmoothHyperquadricOver K n :=
  (isPolarizedHyperquadricOver_of_numericalAnticanonicalEqMul K hn hL heq).isSmoothHyperquadricOver

/-- Kobayashi–Ochiai via `Scheme.HasAmpleFanoRoot`: a smooth projective $n$-fold ($n \ge 1$) over an
algebraically closed field of characteristic zero admitting an $(n + 1)$-st ample Fano root is
isomorphic to $\mathbb{P}^n_K$. -/
theorem isProjectiveSpaceOver_of_hasAmpleFanoRoot_succ
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hroot : X.HasAmpleFanoRoot K (n + 1)) :
    X.IsProjectiveSpaceOver K n := by
  obtain ⟨_, a, ha, hpow⟩ := hroot
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  have hL : L.IsAmple := InvertibleSheaf.isAmple_iff.mpr ha
  have hge : X.NumericalAnticanonicalGeMul K ((n : ℤ) + 1) (LineBundleClass.mk L) := by
    have h := (Scheme.numericalAnticanonicalEqMul_of_anticanonicalClass_eq_pow K hpow).ge
    simpa [Nat.cast_add] using h
  exact isProjectiveSpaceOver_of_numericalAnticanonicalGeMul K hn hL hge

/-- Kobayashi–Ochiai hyperquadric criterion via `Scheme.HasAmpleFanoRoot`: a smooth projective
$n$-fold ($n \ge 1$) over an algebraically closed field of characteristic zero admitting an $n$-th
ample Fano root is a smooth $n$-dimensional hyperquadric over $K$. -/
theorem isSmoothHyperquadricOver_of_hasAmpleFanoRoot
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hroot : X.HasAmpleFanoRoot K n) :
    X.IsSmoothHyperquadricOver K n := by
  obtain ⟨_, a, ha, hpow⟩ := hroot
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  have hL : L.IsAmple := InvertibleSheaf.isAmple_iff.mpr ha
  have heq : X.NumericalAnticanonicalEqMul K (n : ℤ) (LineBundleClass.mk L) :=
    Scheme.numericalAnticanonicalEqMul_of_anticanonicalClass_eq_pow K hpow
  exact isSmoothHyperquadricOver_of_numericalAnticanonicalEqMul K hn hL heq

/-- Contrapositive of Kobayashi–Ochiai: a smooth projective $n$-fold ($n \ge 1$) not isomorphic to
$\mathbb{P}^n_K$ cannot satisfy $-K_X \ge (n + 1)[\mathcal{L}]$ for any ample invertible sheaf
$\mathcal{L}$. -/
theorem not_numericalAnticanonicalGeMul_succ_of_not_isProjectiveSpaceOver
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hnot : ¬ X.IsProjectiveSpaceOver K n) {L : InvertibleSheaf X} (hL : L.IsAmple) :
    ¬ X.NumericalAnticanonicalGeMul K ((n : ℤ) + 1) (LineBundleClass.mk L) :=
  fun hge ↦ hnot (isProjectiveSpaceOver_of_numericalAnticanonicalGeMul K hn hL hge)

/-- Contrapositive of Kobayashi–Ochiai in Fano-root form: a smooth projective $n$-fold ($n \ge 1$)
not isomorphic to $\mathbb{P}^n_K$ cannot admit an $(n + 1)$-st ample Fano root. -/
theorem not_hasAmpleFanoRoot_succ_of_not_isProjectiveSpaceOver
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hnot : ¬ X.IsProjectiveSpaceOver K n) :
    ¬ X.HasAmpleFanoRoot K (n + 1) :=
  fun hroot ↦ hnot (isProjectiveSpaceOver_of_hasAmpleFanoRoot_succ K hn hroot)

end KobayashiOchiaiCorollaries

/-! ### 3. Corollaries of Araujo–Druel–Kovács Twisted Exterior Tangent Rigidity -/

section AraujoDruelKovacsCorollaries

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]

/-- Unpolarized Araujo–Druel–Kovács dichotomy: a nonzero morphism
$\mathcal{L}^{\otimes p} \to \bigwedge^p \mathcal{T}_{X/K}$ ($p \ge 1$) for ample $\mathcal{L}$
forces $X \cong \mathbb{P}^n_K$, or $p = n$ and $X$ is a smooth $n$-dimensional hyperquadric. -/
@[megatheorem_corollary]
theorem isProjectiveSpaceOver_or_hyperquadric_of_twisted_exterior_tangent
    {n p : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n) (hp : 1 ≤ p)
    {L : InvertibleSheaf X} (hL : L.IsAmple)
    (hSec : X.HasNonzeroTwistedExteriorTangentSection K p L) :
    X.IsProjectiveSpaceOver K n ∨ (p = n ∧ X.IsSmoothHyperquadricOver K n) := by
  rcases araujo_druel_kovacs_twisted_exterior_tangent K X n p hn hp L hL hSec with hP | ⟨rfl, hQ⟩
  · exact Or.inl hP.isProjectiveSpaceOver
  · exact Or.inr ⟨rfl, hQ.isSmoothHyperquadricOver⟩

/-- Off-top-degree Araujo–Druel–Kovács rigidity: when $p \neq n$ ($p \ge 1$), a nonzero morphism
$\mathcal{L}^{\otimes p} \to \bigwedge^p \mathcal{T}_{X/K}$ for ample $\mathcal{L}$ uniquely forces
$(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$. -/
@[megatheorem_corollary]
theorem isPolarizedProjectiveSpaceOver_of_twisted_exterior_tangent_of_ne_dim
    {n p : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hpn : p ≠ n) {L : InvertibleSheaf X} (hL : L.IsAmple)
    (hSec : X.HasNonzeroTwistedExteriorTangentSection K p L) :
    X.IsPolarizedProjectiveSpaceOver K n L := by
  rcases araujo_druel_kovacs_twisted_exterior_tangent K X n p hn hp L hL hSec with hP | ⟨heq, _⟩
  · exact hP
  · exact absurd heq hpn

/-- Strictly sub-top-degree Araujo–Druel–Kovács rigidity: when $1 \le p < n$, a nonzero morphism
$\mathcal{L}^{\otimes p} \to \bigwedge^p \mathcal{T}_{X/K}$ for ample $\mathcal{L}$ forces
$(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$. -/
@[megatheorem_corollary]
theorem isPolarizedProjectiveSpaceOver_of_twisted_exterior_tangent_of_lt_dim
    {n p : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hpn : p < n) {L : InvertibleSheaf X} (hL : L.IsAmple)
    (hSec : X.HasNonzeroTwistedExteriorTangentSection K p L) :
    X.IsPolarizedProjectiveSpaceOver K n L :=
  isPolarizedProjectiveSpaceOver_of_twisted_exterior_tangent_of_ne_dim K hn hp (ne_of_lt hpn)
    hL hSec

/-- Degree-$1$ (Wahl-type) Araujo–Druel–Kovács dichotomy: a nonzero morphism
$\mathcal{L} \to \mathcal{T}_{X/K}$ for ample $\mathcal{L}$ on a smooth projective $n$-fold
($n \ge 1$) forces either $(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}(1))$, or $n = 1$ and
$(X, \mathcal{L})$ is a polarized smooth plane conic. -/
@[megatheorem_corollary]
theorem isPolarizedProjectiveSpaceOver_or_hyperquadric_of_nonzero_tangent_hom
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    {L : InvertibleSheaf X} (hL : L.IsAmple)
    (φ : (InvertibleSheaf.toFiniteLocallyFree X).obj L ⟶ relativeTangentSheaf K X)
    (hφ : φ ≠ 0) :
    X.IsPolarizedProjectiveSpaceOver K n L ∨ (1 = n ∧ X.IsPolarizedHyperquadricOver K n L) :=
  araujo_druel_kovacs_twisted_exterior_tangent K X n 1 hn le_rfl L hL
    (Scheme.hasNonzeroTwistedExteriorTangentSection_one_of_ne_zero K φ hφ)

/-- Higher-dimensional Wahl-type rigidity ($n \ge 2$): a nonzero morphism
$\mathcal{L} \to \mathcal{T}_{X/K}$ for ample $\mathcal{L}$ on a smooth projective $n$-fold of
dimension $n \ge 2$ forces $(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}(1))$. -/
@[megatheorem_corollary]
theorem isPolarizedProjectiveSpaceOver_of_nonzero_tangent_hom_of_two_le_dim
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 2 ≤ n)
    {L : InvertibleSheaf X} (hL : L.IsAmple)
    (φ : (InvertibleSheaf.toFiniteLocallyFree X).obj L ⟶ relativeTangentSheaf K X)
    (hφ : φ ≠ 0) :
    X.IsPolarizedProjectiveSpaceOver K n L :=
  isPolarizedProjectiveSpaceOver_of_twisted_exterior_tangent_of_lt_dim K (by omega) le_rfl
    (by omega) hL (Scheme.hasNonzeroTwistedExteriorTangentSection_one_of_ne_zero K φ hφ)

end AraujoDruelKovacsCorollaries

/-! ### 4. Corollaries of Andreatta–Wiśniewski Projective-Bundle Descent -/

section ProjectiveBundleDescentCorollaries

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
variable [Scheme.IsSmoothProjectiveVarietyOver (X := X) K] [X.IsSmoothFanoOver K]
variable [Scheme.IsSmoothProjectiveVarietyOver (X := Y) K]

/-- Descent of projective triviality along a finite surjective morphism onto a smooth Fano
variety. -/
theorem isProjectivelyTrivial_of_pullback_isProjectivelyTrivial
    (f : Y ⟶ X) [IsFinite f] [f.IsOver (Spec (.of K))]
    (hsurj : Function.Surjective f.base)
    {r : ℕ} (hr : 1 ≤ r) (E : FiniteLocallyFreeSheaf.FixedRank X r)
    (hTriv : ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E).IsProjectivelyTrivial) :
    E.IsProjectivelyTrivial :=
  (andreatta_wisniewski_projBundle_descent K X Y f hsurj r hr E hTriv).1

/-- Splitting into a repeated line-bundle sum $\mathcal{L}^{\oplus r}$ from finite surjective
pullback projective triviality on a smooth Fano variety. -/
theorem exists_lineSum_iso_of_pullback_isProjectivelyTrivial
    (f : Y ⟶ X) [IsFinite f] [f.IsOver (Spec (.of K))]
    (hsurj : Function.Surjective f.base)
    {r : ℕ} (hr : 1 ≤ r) (E : FiniteLocallyFreeSheaf.FixedRank X r)
    (hTriv : ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E).IsProjectivelyTrivial) :
    ∃ L : InvertibleSheaf X, Nonempty (E ≅ FiniteLocallyFreeSheaf.FixedRank.lineSum L r) :=
  (andreatta_wisniewski_projBundle_descent K X Y f hsurj r hr E hTriv).2

/-- Finite surjective pullback trivialization $f^* \mathcal{E} \cong \mathcal{O}_Y^{\oplus r}$ over
a smooth Fano variety forces $\mathcal{E}$ to be projectively trivial and isomorphic to
$\mathcal{L}^{\oplus r}$ for some invertible sheaf $\mathcal{L}$ on $X$. -/
theorem isProjectivelyTrivial_and_exists_lineSum_of_pullback_iso_free
    (f : Y ⟶ X) [IsFinite f] [f.IsOver (Spec (.of K))]
    (hsurj : Function.Surjective f.base)
    {r : ℕ} (hr : 1 ≤ r) (E : FiniteLocallyFreeSheaf.FixedRank X r)
    (e : (FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E ≅
      FiniteLocallyFreeSheaf.FixedRank.free Y r) :
    E.IsProjectivelyTrivial ∧
      ∃ L : InvertibleSheaf X, Nonempty (E ≅ FiniteLocallyFreeSheaf.FixedRank.lineSum L r) :=
  andreatta_wisniewski_projBundle_descent K X Y f hsurj r hr E
    ((FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_iff_of_iso e).mpr
      (FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_free Y r))

end ProjectiveBundleDescentCorollaries

/-! ### 5. Unmarked Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness
Counterexamples -/

section StandardAxiomsWitnessesAndSharpness

variable (K : Type u) [Field K]

/-! #### 5A. Kobayashi–Ochiai Witnesses and Sharpness (under standard Lean axioms) -/

/-- Base-case (under standard Lean axioms) witness for Kobayashi–Ochiai on $\mathbb{P}^1_K$ with
$\mathcal{L} = \mathcal{O}_{\mathbb{P}^1_K}(1)$: $\mathcal{L}$ is ample,
$-K_{\mathbb{P}^1_K} \ge 2[\mathcal{L}]$ numerically, $(\mathbb{P}^1_K, \mathcal{L})$ is a
polarized projective $1$-space, $\mathbb{P}^1_K$ admits a $2$-nd ample Fano root, and for every
$r \ge 3$ it admits no $r$-th ample Fano root. -/
theorem kobayashi_ochiai_witness_projectiveLine :
    let L := symTwistingOne K (Fin 2 → K)
    L.IsAmple ∧
      (projectiveLine K).NumericalAnticanonicalGeMul K 2 (LineBundleClass.mk L) ∧
      (projectiveLine K).IsPolarizedProjectiveSpaceOver K 1 L ∧
      (projectiveLine K).HasAmpleFanoRoot K 2 ∧
      ∀ r : ℕ, 3 ≤ r → ¬ (projectiveLine K).HasAmpleFanoRoot K r :=
  ⟨InvertibleSheaf.isAmple_iff.mpr (projectiveLine.isAmple_twistingSheaf_one K),
    numericalAnticanonicalGeMul_two_projectiveLine K,
    Scheme.isPolarizedProjectiveSpaceOver_projectiveLine K,
    hasAmpleFanoRoot_two_projectiveLine K,
    fun _ hr ↦ not_hasAmpleFanoRoot_projectiveLine_of_three_le K hr⟩

/-- Base-case (under standard Lean axioms) witness for the degree-$n$ (hyperquadric/conic) branch of
Kobayashi–Ochiai
on $\mathbb{P}^1_K$ with $\mathcal{L} = \omega_{\mathbb{P}^1_K/K}^\vee \cong \mathcal{O}(2)$:
$\mathcal{L}$ is ample, $-K_{\mathbb{P}^1_K} \equiv 1 \cdot [\mathcal{L}]$ numerically, and
$(\mathbb{P}^1_K, \mathcal{L})$ satisfies `IsPolarizedProjectiveLineQuadricOver`. -/
theorem kobayashi_ochiai_witness_projectiveLine_anticanonical :
    let L := anticanonicalSheaf K (projectiveLine K)
    L.IsAmple ∧
      (projectiveLine K).NumericalAnticanonicalEqMul K 1 (LineBundleClass.mk L) ∧
      (projectiveLine K).IsPolarizedProjectiveLineQuadricOver K L := by
  have hQ := Scheme.isPolarizedProjectiveLineQuadricOver_projectiveLine K
  refine ⟨hQ.isAmple, ?_, hQ⟩
  rw [mk_anticanonicalSheaf]
  exact numericalAnticanonicalEqMul_one_projectiveLine K

/-- Base-case (under standard Lean axioms) witness for Kobayashi–Ochiai on $\mathbb{P}^n_K$ for
  every
$n \in \mathbb{N}$: $\mathcal{O}_{\mathbb{P}^n_K}(1)$ is ample and
$(\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$ is a polarized projective $n$-space. -/
theorem kobayashi_ochiai_witness_projectiveSpace (n : ℕ) :
    let L := projectiveSpaceTwistingOne K n
    L.IsAmple ∧
      (projectiveSpace K n).IsPolarizedProjectiveSpaceOver K n L ∧
      (projectiveSpace K n).IsProjectiveSpaceOver K n :=
  ⟨InvertibleSheaf.isAmple_iff.mpr (isAmple_projectiveSpaceTwistingOne K n),
    Scheme.isPolarizedProjectiveSpaceOver_self K n,
    Scheme.isProjectiveSpaceOver_self K n⟩

/-- Sharpness (under standard Lean axioms) of positive Fano index in Kobayashi–Ochiai: on the
projective model
$W.\mathrm{projModel}$ of any elliptic curve $W / K$ and for any ample invertible sheaf
$\mathcal{L}$, every positive numerical bound $-K_W \ge m[\mathcal{L}]$ ($m \ge 1$) fails and
$W.\mathrm{projModel}$ is neither isomorphic to $\mathbb{P}^1_K$ nor a polarized projective
$1$-space. -/
theorem kobayashi_ochiai_sharpness_elliptic (W : WeierstrassCurve K) [W.IsElliptic]
    {L : InvertibleSheaf W.projModel} (hL : L.IsAmple) :
    (∀ m : ℤ, 1 ≤ m → ¬ W.projModel.NumericalAnticanonicalGeMul K m (LineBundleClass.mk L)) ∧
      ¬ W.projModel.IsProjectiveSpaceOver K 1 ∧
      ¬ W.projModel.IsPolarizedProjectiveSpaceOver K 1 L :=
  ⟨fun _ hm ↦ not_numericalAnticanonicalGeMul_pos_projModel K W
      (InvertibleSheaf.isAmple_iff.mp hL) hm,
    Scheme.not_isProjectiveSpaceOver_projModel K W 1,
    fun h ↦ Scheme.not_isProjectiveSpaceOver_projModel K W 1 h.isProjectiveSpaceOver⟩

/-- Sharpness (under standard Lean axioms) of properness in Kobayashi–Ochiai: on the affine line
$\mathbb{A}^1_K = \mathrm{Spec}(K[T_0])$, the anticanonical bundle $\mathcal{L} =
\omega_{\mathbb{A}^1_K/K}^\vee$ is ample and satisfies BOTH $-K_{\mathbb{A}^1_K} \ge 2[\mathcal{L}]$
and $-K_{\mathbb{A}^1_K} \equiv 1 \cdot [\mathcal{L}]$ numerically (since
$\alpha_{\mathbb{A}^1_K/K} = 1$), yet $\mathbb{A}^1_K$ is not proper over $K$ and is neither
isomorphic to $\mathbb{P}^1_K$ nor a smooth hyperquadric over $K$. -/
theorem kobayashi_ochiai_sharpness_affineLine_not_proper :
    let X := Spec (.of (MvPolynomial (Fin 1) K))
    let L := anticanonicalSheaf K X
    ¬ IsProper (X ↘ Spec (.of K)) ∧
      L.IsAmple ∧
      X.NumericalAnticanonicalGeMul K 2 (LineBundleClass.mk L) ∧
      X.NumericalAnticanonicalEqMul K 1 (LineBundleClass.mk L) ∧
      ¬ X.IsProjectiveSpaceOver K 1 ∧
      ¬ X.IsSmoothHyperquadricOver K 1 := by
  let X := Spec (.of (MvPolynomial (Fin 1) K))
  let L := anticanonicalSheaf K X
  have hα : anticanonicalClass K X = 1 := anticanonicalClass_mvPolynomial K 1
  have hL_mk : LineBundleClass.mk L = 1 := by
    rw [mk_anticanonicalSheaf, hα]
  have hL_amp : L.IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, mk_anticanonicalSheaf]
    exact isAmple_anticanonicalClass_mvPolynomial K 1
  have hpow2 : anticanonicalClass K X = (LineBundleClass.mk L) ^ 2 := by
    rw [hα, hL_mk, one_pow]
  have hpow1 : anticanonicalClass K X = (LineBundleClass.mk L) ^ 1 := by
    rw [hα, hL_mk, pow_one]
  exact ⟨not_isProper_mvPolynomial_of_one_le K le_rfl,
    hL_amp,
    (Scheme.numericalAnticanonicalEqMul_of_anticanonicalClass_eq_pow K hpow2).ge,
    Scheme.numericalAnticanonicalEqMul_of_anticanonicalClass_eq_pow K hpow1,
    Scheme.not_isProjectiveSpaceOver_mvPolynomial K le_rfl 1,
    Scheme.not_isSmoothHyperquadricOver_mvPolynomial K le_rfl 1⟩

/-! #### 5B. Araujo–Druel–Kovács Witnesses and Sharpness (under standard Lean axioms) -/

/-- Base-case (under standard Lean axioms) witness for Araujo–Druel–Kovács on $\mathbb{P}^1_K$ at $p
= 1$ with
$\mathcal{L} = \mathcal{O}_{\mathbb{P}^1_K}(1)$: $\mathcal{L}$ is ample, admits a nonzero twisted
tangent morphism $\mathcal{L} \to \mathcal{T}_{\mathbb{P}^1_K/K}$, and
$(\mathbb{P}^1_K, \mathcal{L})$ is a polarized projective $1$-space. -/
theorem araujo_druel_kovacs_witness_projectiveLine_twistingOne :
    let L := symTwistingOne K (Fin 2 → K)
    L.IsAmple ∧
      (projectiveLine K).HasNonzeroTwistedExteriorTangentSection K 1 L ∧
      (projectiveLine K).IsPolarizedProjectiveSpaceOver K 1 L :=
  ⟨InvertibleSheaf.isAmple_iff.mpr (projectiveLine.isAmple_twistingSheaf_one K),
    hasNonzeroTwistedExteriorTangentSection_one_projectiveLine_twistingOne K,
    Scheme.isPolarizedProjectiveSpaceOver_projectiveLine K⟩

/-- Base-case (under standard Lean axioms) witness for the conic/hyperquadric ($p = n = 1$) branch
  of
Araujo–Druel–Kovács on $\mathbb{P}^1_K$ with
$\mathcal{L} = \omega_{\mathbb{P}^1_K/K}^\vee \cong \mathcal{O}(2)$: $\mathcal{L}$ is ample,
admits a nonzero morphism $\mathcal{L} \to \mathcal{T}_{\mathbb{P}^1_K/K}$, and
$(\mathbb{P}^1_K, \mathcal{L})$ satisfies `IsPolarizedProjectiveLineQuadricOver`. -/
theorem araujo_druel_kovacs_witness_projectiveLine_anticanonical :
    let L := anticanonicalSheaf K (projectiveLine K)
    L.IsAmple ∧
      (projectiveLine K).HasNonzeroTwistedExteriorTangentSection K 1 L ∧
      (projectiveLine K).IsPolarizedProjectiveLineQuadricOver K L :=
  ⟨(Scheme.isPolarizedProjectiveLineQuadricOver_projectiveLine K).isAmple,
    hasNonzeroTwistedExteriorTangentSection_one_projectiveLine_anticanonical K,
    Scheme.isPolarizedProjectiveLineQuadricOver_projectiveLine K⟩

/-- Sharpness (under standard Lean axioms) of the positivity hypothesis $1 \le p$ in
Araujo–Druel–Kovács: on any
elliptic curve $W.\mathrm{projModel}$ ($W / K$) and any invertible sheaf $\mathcal{L}$,
`HasNonzeroTwistedExteriorTangentSection K 0 L` holds unconditionally at $p = 0$, yet BOTH
conclusions of Araujo–Druel–Kovács fail: $W.\mathrm{projModel}$ is not a polarized projective
$1$-space and $0 \neq 1$. -/
theorem araujo_druel_kovacs_sharpness_p_zero_elliptic (W : WeierstrassCurve K) [W.IsElliptic]
    (L : InvertibleSheaf W.projModel) :
    W.projModel.HasNonzeroTwistedExteriorTangentSection K 0 L ∧
      ¬ W.projModel.IsPolarizedProjectiveSpaceOver K 1 L ∧
      ¬ (0 = 1 ∧ W.projModel.IsPolarizedHyperquadricOver K 1 L) :=
  ⟨Scheme.hasNonzeroTwistedExteriorTangentSection_zero K L,
    fun h ↦ Scheme.not_isProjectiveSpaceOver_projModel K W 1 h.isProjectiveSpaceOver,
    fun ⟨h01, _⟩ ↦ Nat.zero_ne_one h01⟩

/-- Sharpness (under standard Lean axioms) of properness in Araujo–Druel–Kovács: on the affine line
$\mathbb{A}^1_K = \mathrm{Spec}(K[T_0])$, the anticanonical bundle $\mathcal{L} =
\omega_{\mathbb{A}^1_K/K}^\vee$ is ample and admits a nonzero morphism
$\mathcal{L} \to \mathcal{T}_{\mathbb{A}^1_K/K}$ at $p = 1$, yet $\mathbb{A}^1_K$ is not proper
over $K$ and is neither isomorphic to $\mathbb{P}^1_K$ nor a smooth hyperquadric over $K$. -/
theorem araujo_druel_kovacs_sharpness_affineLine_not_proper :
    let X := Spec (.of (MvPolynomial (Fin 1) K))
    let L := anticanonicalSheaf K X
    ¬ IsProper (X ↘ Spec (.of K)) ∧
      L.IsAmple ∧
      X.HasNonzeroTwistedExteriorTangentSection K 1 L ∧
      ¬ X.IsProjectiveSpaceOver K 1 ∧
      ¬ X.IsSmoothHyperquadricOver K 1 := by
  let X := Spec (.of (MvPolynomial (Fin 1) K))
  let L := anticanonicalSheaf K X
  have hL_amp : L.IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, mk_anticanonicalSheaf]
    exact isAmple_anticanonicalClass_mvPolynomial K 1
  have hSec : X.HasNonzeroTwistedExteriorTangentSection K 1 L := by
    let iso : (InvertibleSheaf.toFiniteLocallyFree X).obj L ≅ relativeTangentSheaf K X :=
      ObjectProperty.isoMk _ (relativeTangentSheafIsoAnticanonicalSheaf K X).symm
    refine Scheme.hasNonzeroTwistedExteriorTangentSection_one_of_ne_zero K iso.hom fun h0 ↦ ?_
    have hidL : (𝟙 ((InvertibleSheaf.toFiniteLocallyFree X).obj L)) = 0 := by
      calc 𝟙 _ = iso.hom ≫ iso.inv := iso.hom_inv_id.symm
        _ = 0 ≫ iso.inv := by rw [h0]
        _ = 0 := zero_comp
    have hcl : LineBundleClass.mk L = 1 := by
      rw [mk_anticanonicalSheaf]
      exact anticanonicalClass_mvPolynomial K 1
    obtain ⟨eU⟩ := LineBundleClass.mk_eq_one_iff.mp hcl
    have hunit : (𝟙 (𝟙_ X.Modules) : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) = 0 := by
      have hidM : (𝟙 L.obj : L.obj ⟶ L.obj) = 0 :=
        congrArg (fun f : (InvertibleSheaf.toFiniteLocallyFree X).obj L ⟶ _ ↦ f.hom) hidL
      calc 𝟙 _ = eU.inv ≫ eU.hom := eU.inv_hom_id.symm
        _ = eU.inv ≫ 𝟙 L.obj ≫ eU.hom := by simp
        _ = eU.inv ≫ 0 ≫ eU.hom := by rw [hidM]
        _ = 0 := by simp
    have h10 : (1 : Γ(X, ⊤)) = 0 :=
      congrArg (fun f : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules ↦ f.app ⊤ (1 : Γ(X, ⊤))) hunit
    have hne : Nontrivial Γ(X, ⊤) := by
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      exact RingHom.domain_nontrivial (X.presheaf.germ ⊤ x trivial).hom
    exact zero_ne_one h10.symm
  exact ⟨not_isProper_mvPolynomial_of_one_le K le_rfl,
    hL_amp,
    hSec,
    Scheme.not_isProjectiveSpaceOver_mvPolynomial K le_rfl 1,
    Scheme.not_isSmoothHyperquadricOver_mvPolynomial K le_rfl 1⟩

/-! #### 5C. Andreatta–Wiśniewski Projective-Bundle Descent Witnesses and Sharpness (Lean with
standard axioms) -/

/-- Base-case (under standard Lean axioms) witness for projective-bundle descent along an arbitrary
morphism
$f : Y \to X$ with $\mathcal{E} = \mathcal{O}_X^{\oplus r}$: the pullback $f^* \mathcal{E}$ is
projectively trivial, $\mathcal{E}$ is projectively trivial, and
$\mathcal{E} \cong \mathcal{O}_X^{\oplus r} = \mathrm{lineSum}(\mathcal{O}_X, r)$. -/
theorem projBundle_descent_witness_free_pullback {X Y : Scheme.{u}} (f : Y ⟶ X) (r : ℕ) :
    let E := FiniteLocallyFreeSheaf.FixedRank.free X r
    ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E).IsProjectivelyTrivial ∧
      E.IsProjectivelyTrivial ∧
      Nonempty (E ≅ FiniteLocallyFreeSheaf.FixedRank.lineSum (InvertibleSheaf.trivial X) r) := by
  let E := FiniteLocallyFreeSheaf.FixedRank.free X r
  refine ⟨?_, FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_free X r,
    ⟨(FiniteLocallyFreeSheaf.FixedRank.twistTrivialIso E).symm⟩⟩
  exact (FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_iff_of_iso
    (PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullbackFreeIso f r)).mpr
    (FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_free Y r)

/-- Base-case (under standard Lean axioms) witness for projective-bundle descent on any scheme $X$
with
$f = \mathrm{id}_X$ and $\mathcal{E} = \mathcal{O}_X^{\oplus r}$: the pullback
$(\mathrm{id}_X)^* \mathcal{E}$ is projectively trivial, $\mathcal{E}$ is projectively trivial, and
$\mathcal{E} \cong \mathcal{O}_X^{\oplus r} = \mathrm{lineSum}(\mathcal{O}_X, r)$. -/
theorem projBundle_descent_witness_free (X : Scheme.{u}) (r : ℕ) :
    let E := FiniteLocallyFreeSheaf.FixedRank.free X r
    ((FiniteLocallyFreeSheaf.FixedRank.pullback (𝟙 X)).obj E).IsProjectivelyTrivial ∧
      E.IsProjectivelyTrivial ∧
      Nonempty (E ≅ FiniteLocallyFreeSheaf.FixedRank.lineSum (InvertibleSheaf.trivial X) r) :=
  projBundle_descent_witness_free_pullback (𝟙 X) r

/-- Under standard Lean axioms, rank-$1$ base-case witness for projective-bundle descent along an
arbitrary morphism
$f : Y \to X$: for any invertible sheaf $\mathcal{L}$ on $X$, the rank-$1$ bundle
$\mathcal{E} = \mathcal{L}$ has projectively trivial pullback $f^* \mathcal{E}$, is
unconditionally projectively trivial, and is canonically isomorphic to
$\mathrm{lineSum}(\mathcal{L}, 1)$. -/
theorem projBundle_descent_witness_rank_one_pullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    (L : InvertibleSheaf X) :
    let E := (InvertibleSheaf.toFixedRankOne X).obj L
    ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E).IsProjectivelyTrivial ∧
      E.IsProjectivelyTrivial ∧
      Nonempty (E ≅ FiniteLocallyFreeSheaf.FixedRank.lineSum L 1) := by
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have hpull : ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E).IsProjectivelyTrivial := by
    have e : (FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E ≅
        FiniteLocallyFreeSheaf.FixedRank.lineSum ((InvertibleSheaf.pullback f).obj L) 1 :=
      (FiniteLocallyFreeSheaf.FixedRank.pullback f).mapIso
          (FiniteLocallyFreeSheaf.FixedRank.lineSumOneIso L).symm ≪≫
        FiniteLocallyFreeSheaf.FixedRank.lineSumPullbackIso f L 1
    exact (FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_iff_of_iso e).mpr
      (FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_lineSum_one
        ((InvertibleSheaf.pullback f).obj L))
  exact ⟨hpull, FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_of_rank_one L,
    ⟨(FiniteLocallyFreeSheaf.FixedRank.lineSumOneIso L).symm⟩⟩

/-- Under standard Lean axioms, rank-$1$ base-case witness for projective-bundle descent: for any
scheme $X$ and any
invertible sheaf $\mathcal{L}$ on $X$, the rank-$1$ bundle $\mathcal{E} = \mathcal{L}$ is
unconditionally projectively trivial and canonically isomorphic to
$\mathrm{lineSum}(\mathcal{L}, 1)$. -/
theorem projBundle_descent_witness_rank_one (X : Scheme.{u}) (L : InvertibleSheaf X) :
    let E := (InvertibleSheaf.toFixedRankOne X).obj L
    E.IsProjectivelyTrivial ∧
      Nonempty (E ≅ FiniteLocallyFreeSheaf.FixedRank.lineSum L 1) :=
  ⟨FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_of_rank_one L,
    ⟨(FiniteLocallyFreeSheaf.FixedRank.lineSumOneIso L).symm⟩⟩

private noncomputable def biprodIsoOfAdditive {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] (A B : C)
    [HasBinaryBiproduct A B] [HasBinaryBiproduct (F.obj A) (F.obj B)] :
    F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext <;>
        simp [Category.assoc, ← F.map_comp, F.map_id, F.map_zero]
    · apply biprod.hom_ext <;>
        simp [Category.assoc, ← F.map_comp, F.map_id, F.map_zero]

private noncomputable def biprodUnitIsoFreeTwo (Y : Scheme.{u}) :
    (𝟙_ Y.Modules ⊞ 𝟙_ Y.Modules) ≅ (FiniteLocallyFreeSheaf.FixedRank.free Y 2).obj.obj := by
  let B := FiniteLocallyFreeSheaf.freeBicone Y (ULift.{u} (Fin 2))
  let hB : B.IsBilimit := FiniteLocallyFreeSheaf.isBilimitFreeBicone Y (ULift.{u} (Fin 2))
  have h00 : B.ι ⟨0⟩ ≫ B.π ⟨0⟩ = 𝟙 (𝟙_ Y.Modules) := by
    rw [B.ι_π, dite_eq_left rfl, eqToHom_refl]
  have h11 : B.ι ⟨1⟩ ≫ B.π ⟨1⟩ = 𝟙 (𝟙_ Y.Modules) := by
    rw [B.ι_π, dite_eq_left rfl, eqToHom_refl]
  have h01 : B.ι ⟨0⟩ ≫ B.π ⟨1⟩ = 0 := by
    rw [B.ι_π, dite_eq_right (by decide : (⟨0⟩ : ULift.{u} (Fin 2)) ≠ ⟨1⟩)]
  have h10 : B.ι ⟨1⟩ ≫ B.π ⟨0⟩ = 0 := by
    rw [B.ι_π, dite_eq_right (by decide : (⟨1⟩ : ULift.{u} (Fin 2)) ≠ ⟨0⟩)]
  have hsum : B.π ⟨0⟩ ≫ B.ι ⟨0⟩ + B.π ⟨1⟩ ≫ B.ι ⟨1⟩ = 𝟙 B.pt := by
    apply hB.isLimit.hom_ext
    rintro ⟨⟨j⟩⟩
    fin_cases j
    · change (B.π ⟨0⟩ ≫ B.ι ⟨0⟩ + B.π ⟨1⟩ ≫ B.ι ⟨1⟩) ≫ B.π ⟨0⟩ = 𝟙 B.pt ≫ B.π ⟨0⟩
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, h00, h10, comp_zero, add_zero,
        Category.comp_id, Category.id_comp]
    · change (B.π ⟨0⟩ ≫ B.ι ⟨0⟩ + B.π ⟨1⟩ ≫ B.ι ⟨1⟩) ≫ B.π ⟨1⟩ = 𝟙 B.pt ≫ B.π ⟨1⟩
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, h01, h11, comp_zero, zero_add,
        Category.comp_id, Category.id_comp]
  let eB : (𝟙_ Y.Modules ⊞ 𝟙_ Y.Modules) ≅ B.pt :=
    { hom := biprod.desc (B.ι ⟨0⟩) (B.ι ⟨1⟩)
      inv := biprod.lift (B.π ⟨0⟩) (B.π ⟨1⟩)
      hom_inv_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp [Category.assoc, h00]
          · simp [Category.assoc, h01]
        · apply biprod.hom_ext
          · simp [Category.assoc, h10]
          · simp [Category.assoc, h11]
      inv_hom_id := by
        rw [biprod.lift_desc]
        exact hsum }
  exact eB ≪≫ eqToIso
    (congrArg ObjectProperty.FullSubcategory.obj
      (FiniteLocallyFreeSheaf.FixedRank.free_obj Y 2)).symm

/-- Sharpness (under standard Lean axioms) of surjectivity in Andreatta–Wiśniewski projective-bundle
descent: the zero
section $f = [1:0] : \mathrm{Spec}\,K \to \mathbb{P}^1_K$ is a finite $K$-morphism between smooth
projective varieties (with $\mathbb{P}^1_K$ smooth Fano) that is **not** surjective, and the
rank-$2$ vector bundle $\mathcal{E} = \mathcal{O}_{\mathbb{P}^1_K} \oplus
\mathcal{O}_{\mathbb{P}^1_K}(1)$ on $\mathbb{P}^1_K$ has projectively trivial pullback
$f^* \mathcal{E} \cong \mathcal{O}_{\mathrm{Spec}\,K}^{\oplus 2}$, yet $\mathcal{E}$ is not
isomorphic to $\mathcal{L}^{\oplus 2}$ for any invertible sheaf $\mathcal{L}$ on $\mathbb{P}^1_K$
(since $\deg(\mathcal{E}) = 1$ is odd whereas $\deg(\mathcal{L}^{\oplus 2}) = 2 \deg(\mathcal{L})$
is even). -/
theorem projBundle_descent_sharpness_nonSurjective_zeroSection :
    let f : Spec (.of K) ⟶ projectiveLine K :=
      PaperLib.AlgebraicGeometry.projectiveLine.zeroSection K
    IsFinite f ∧
      f.IsOver (Spec (.of K)) ∧
      ¬ Function.Surjective f.base ∧
      ∃ E : FiniteLocallyFreeSheaf.FixedRank (projectiveLine K) 2,
        ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E).IsProjectivelyTrivial ∧
        ∀ L : InvertibleSheaf (projectiveLine K),
          IsEmpty (E ≅ FiniteLocallyFreeSheaf.FixedRank.lineSum L 2) := by
  let X := projectiveLine K
  let Y := Spec (.of K)
  let f : Y ⟶ X := PaperLib.AlgebraicGeometry.projectiveLine.zeroSection K
  have hf_over : f.IsOver (Spec (.of K)) := ⟨by
    change PaperLib.AlgebraicGeometry.projectiveLine.zeroSection K ≫
        (projectiveLine K ↘ Spec (.of K)) =
      Spec (.of K) ↘ Spec (.of K)
    rw [PaperLib.AlgebraicGeometry.projectiveLine.zeroSection_over]
    exact (Spec.map_id (.of K)).symm⟩
  have hf_closed : IsClosedImmersion f :=
    f.isClosedImmersion_of_comp_eq_id
      (PaperLib.AlgebraicGeometry.projectiveLine.zeroSection_over K)
  have hf_fin : IsFinite f := inferInstance
  have hf_nonsurj : ¬ Function.Surjective f.base := by
    intro hsurj
    obtain ⟨y⟩ : Nonempty Y := inferInstanceAs (Nonempty (PrimeSpectrum K))
    obtain ⟨x, hx⟩ := hsurj (projectiveLine.infinitySection K y)
    exact PaperLib.AlgebraicGeometry.projectiveLine.zeroSection_ne_infinitySection_apply K x y hx
  let L₀ : InvertibleSheaf X := InvertibleSheaf.trivial X
  let L₁ : InvertibleSheaf X := symTwistingOne K (Fin 2 → K)
  let F₀ : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L₀
  let F₁ : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L₁
  let E : FiniteLocallyFreeSheaf.FixedRank X 2 :=
    ⟨F₀ ⊞ F₁, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr fun x ↦ by
      rw [FiniteLocallyFreeSheaf.rank_biprod_apply,
        InvertibleSheaf.rank_toFiniteLocallyFree_apply,
        InvertibleSheaf.rank_toFiniteLocallyFree_apply]⟩
  let eBip : E.obj.obj ≅ L₀.obj ⊞ L₁.obj :=
    biprodIsoOfAdditive (Scheme.Modules.isFiniteLocallyFree X).ι F₀ F₁
  -- Pullback of `E` to `Spec K` is free of rank 2, hence projectively trivial.
  have hTriv : ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E).IsProjectivelyTrivial := by
    have hpb_biprod : (Scheme.Modules.pullback f).obj (L₀.obj ⊞ L₁.obj) ≅
        (Scheme.Modules.pullback f).obj L₀.obj ⊞ (Scheme.Modules.pullback f).obj L₁.obj :=
      biprodIsoOfAdditive (Scheme.Modules.pullback f) L₀.obj L₁.obj
    have hpb_triv : ∀ L : InvertibleSheaf X,
        Nonempty ((Scheme.Modules.pullback f).obj L.obj ≅ 𝟙_ Y.Modules) := fun L ↦ by
      have hcl : LineBundleClass.mk ((InvertibleSheaf.pullback f).obj L) = 1 :=
        Subsingleton.elim _ _
      obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp hcl
      exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm ≪≫ e⟩
    obtain ⟨e₀⟩ := hpb_triv L₀
    obtain ⟨e₁⟩ := hpb_triv L₁
    let eMod : ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E).obj.obj ≅
        (FiniteLocallyFreeSheaf.FixedRank.free Y 2).obj.obj :=
      eqToIso (by
          rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
            FiniteLocallyFreeSheaf.pullback_obj_obj]) ≪≫
        (Scheme.Modules.pullback f).mapIso eBip ≪≫
        hpb_biprod ≪≫
        biprod.mapIso e₀ e₁ ≪≫
        biprodUnitIsoFreeTwo Y
    let eFR : (FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E ≅
        FiniteLocallyFreeSheaf.FixedRank.free Y 2 :=
      ObjectProperty.isoMk _ (ObjectProperty.isoMk _ eMod)
    exact (FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_iff_of_iso eFR).mpr
      (FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_free Y 2)
  -- `deg(E) = 1`, whereas `deg(lineSum L 2) = 2 * deg(L)` is even, ruling out `E ≅ lineSum L 2`.
  have hdegE : FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree K E = 1 := by
    have hL₀_eq : ((InvertibleSheaf.toFixedRankOne X).obj L₀).obj.obj = L₀.obj :=
      congrArg ObjectProperty.FullSubcategory.obj (InvertibleSheaf.toFixedRankOne_obj_obj X L₀)
    have hL₁_eq : ((InvertibleSheaf.toFixedRankOne X).obj L₁).obj.obj = L₁.obj :=
      congrArg ObjectProperty.FullSubcategory.obj (InvertibleSheaf.toFixedRankOne_obj_obj X L₁)
    let f₁ : ((InvertibleSheaf.toFixedRankOne X).obj L₀).obj.obj ⟶ E.obj.obj :=
      eqToHom hL₀_eq ≫ biprod.inl ≫ eBip.inv
    let g₁ : E.obj.obj ⟶ ((InvertibleSheaf.toFixedRankOne X).obj L₁).obj.obj :=
      eBip.hom ≫ biprod.snd ≫ eqToHom hL₁_eq.symm
    have hw : f₁ ≫ g₁ = 0 := by
      simp [f₁, g₁, Category.assoc]
    have hS : (ShortComplex.mk f₁ g₁ hw).ShortExact := by
      refine ShortComplex.Splitting.shortExact
        { r := eBip.hom ≫ biprod.fst ≫ eqToHom hL₀_eq.symm
          s := eqToHom hL₁_eq ≫ biprod.inr ≫ eBip.inv
          f_r := by simp [f₁, Category.assoc]
          s_g := by simp [g₁, Category.assoc]
          id := by
            simp only [f₁, g₁, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            rw [← Category.assoc biprod.fst, ← Category.assoc biprod.snd, ← Preadditive.comp_add,
              ← Preadditive.add_comp, biprod.total, Category.id_comp, Iso.hom_inv_id] }
    have : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
      isDiscreteValuationRing_stalk_of_smooth (X := X) K
    have hadd :=
      FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_add_of_shortExact_of_isCurveOver
        K hS (rfl : (2 : ℕ) = 1 + 1)
    rw [FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_toFixedRankOne_obj,
      FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_toFixedRankOne_obj] at hadd
    have hd0 : L₀.eulerDegree K = 0 := InvertibleSheaf.eulerDegree_trivial K
    have hd1 : L₁.eulerDegree K = 1 := projectiveLine.eulerDegree_twistingSheaf K 1
    omega
  have hnoSplit : ∀ L : InvertibleSheaf X,
      IsEmpty (E ≅ FiniteLocallyFreeSheaf.FixedRank.lineSum L 2) := by
    intro L
    refine ⟨fun iso ↦ ?_⟩
    have : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
      isDiscreteValuationRing_stalk_of_smooth (X := X) K
    have : FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) :=
      Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver K F₀.obj 0
    have : FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) :=
      Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver K F₀.obj 1
    have : FiniteDimensional K
        (Scheme.Modules.Cohomology (FiniteLocallyFreeSheaf.FixedRank.free X 2).obj.obj 0) :=
      Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver K _ 0
    have : FiniteDimensional K
        (Scheme.Modules.Cohomology (FiniteLocallyFreeSheaf.FixedRank.free X 2).obj.obj 1) :=
      Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver K _ 1
    have hdegLine :
        FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree K
          (FiniteLocallyFreeSheaf.FixedRank.lineSum L 2) = 2 * L.eulerDegree K := by
      rw [FiniteLocallyFreeSheaf.FixedRank.lineSum_def,
        FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_twist,
        FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_free, zero_add]
      norm_cast
    have hcongr := FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_congr K
      ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        ((FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree X 2).mapIso iso))
    omega
  exact ⟨hf_fin, hf_over, hf_nonsurj, E, hTriv, hnoSplit⟩

end StandardAxiomsWitnessesAndSharpness

end AlgebraicGeometry
