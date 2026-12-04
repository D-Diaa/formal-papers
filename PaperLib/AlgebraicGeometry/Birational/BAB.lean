module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Divisors
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Models
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.WeightedFano
public import PaperLib.Meta.Megatheorem

import PaperLib.AlgebraicGeometry.Birational.BCHM
import TauCeti.AlgebraicGeometry.CartierDivisor.Degree

/-!
# Birkar's BAB Theorem: Boundedness of $\varepsilon$-lc Fano Varieties

Canonical characteristic-zero `megatheorem` pillar and `@[megatheorem_corollary]` consequences for
Birkar's proof of the Borisov–Alexeev–Borisov (BAB) conjecture (Birkar 2021, *Ann. of Math.*
193(2), 347–405, Theorem 1.1):

- **$\varepsilon$-lc Fano hierarchy (`Scheme.IsEpsLcFanoType`, `Scheme.IsEpsLcLogFano`,
  `Scheme.IsEpsLcWeakFano`, `Scheme.IsEpsLcFano`)**: for a field $k$, dimension $d \in \mathbb{N}$,
  and log discrepancy threshold $\varepsilon \in \mathbb{R}$, a $k$-scheme $X$ is **$\varepsilon$-lc
  Fano-type** (`IsEpsLcFanoType k d ε X`) if $X$ is a normal projective variety over $k$ of
  dimension $d$ admitting a canonical divisor $K_X$ and an effective $\mathbb{R}$-boundary $B \ge 0$
  such that $(X, B)$ is $\varepsilon$-lc and $-(K_X + B)$ is $\mathbb{R}$-nef and $\mathbb{R}$-big.
  Strengthening nef-and-big to $\mathbb{R}$-ample yields `IsEpsLcLogFano`; taking $B = 0$ yields
  `IsEpsLcWeakFano` and `IsEpsLcFano`.
- **Birkar's BAB Megatheorem (`birkar_bab_bounded_epsLcFanoType`, Birkar 2021, Theorem 1.1)**: over
  any algebraically closed field $k$ of characteristic zero, for every $d \in \mathbb{N}$ and
  $\varepsilon > 0$, the class of $d$-dimensional $\varepsilon$-lc Fano-type varieties over $k$
  forms a bounded family (`Scheme.IsBoundedFamily k`).
- **Standard `@[megatheorem_corollary]` corollaries**: boundedness of $\varepsilon$-lc log Fano,
  weak Fano, and Fano varieties; canonical ($1$-lc) Fano and Fano-type varieties; boundedness across
  all dimensions $\le d$ via finite scheme-coproduct unions; monotonicity in $\varepsilon$; and
  downward closure to arbitrary subclasses.
- **Unmarked base cases under standard Lean axioms and hypothesis-sharpness counterexamples**:
  - Dimension $d = 0$ over any algebraically closed field $k$ (in arbitrary characteristic and for
    arbitrary $\varepsilon \in \mathbb{R}$): every $0$-dimensional $\varepsilon$-lc Fano-type
    variety is $k$-isomorphic to $\mathrm{Spec}\,k$, giving a proof under standard Lean axioms of
    BAB at $d = 0$.
  - Dimension $d = 1$ on $\mathbb{P}^1_k$ (over any field $k$): $\mathbb{P}^1_k$ is a $1$-lc Fano
    variety of dimension $1$ whose isomorphism class is bounded.
  - Sharpness at $\varepsilon = 0$: both the singular weighted projective planes
    $\mathbb{P}(1, 1, m)$ ($\mathrm{mld} = 2/m \to 0$) and the smooth Hirzebruch log Fano pairs
    $(\mathbb{F}_m, (1 - 1/m) C_0)$ ($\mathrm{mld} = 1/m \to 0$) have strictly positive MLD yet
    unbounded anticanonical volume and invariants as $m \to \infty$; and dropping properness
    excludes $\mathbb{A}^1_k$ from every bounded family.

## Main declarations

- `PaperLib.AlgebraicGeometry.Birational.Scheme.IsEpsLcFanoType`,
  `PaperLib.AlgebraicGeometry.Birational.Scheme.IsEpsLcLogFano`,
  `PaperLib.AlgebraicGeometry.Birational.Scheme.IsEpsLcWeakFano`,
  `PaperLib.AlgebraicGeometry.Birational.Scheme.IsEpsLcFano` (with `_def`, `_iff`, hierarchy
  implications, and $\varepsilon$-monotonicity).
- `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcFanoType`: canonical BAB
  `megatheorem` pillar.
- `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcLogFano`,
  `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcWeakFano`,
  `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcFano`,
  `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_canonical_fanoType`,
  `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_canonical_fano`,
  `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcFanoType_le_dim`,
  `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcLogFano_le_dim`,
  `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcFano_le_dim`,
  `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcFanoType_of_le`,
  `PaperLib.AlgebraicGeometry.Birational.birkar_bab_bounded_epsLcFanoType_subclass`: standard
  `@[megatheorem_corollary]` consequences.
- `PaperLib.AlgebraicGeometry.Birational.isEpsLcFano_spec_self`,
  `PaperLib.AlgebraicGeometry.Birational.isBoundedFamily_epsLcFanoType_dim_zero`,
  `PaperLib.AlgebraicGeometry.Birational.isEpsLcFano_projectiveLine`,
  `PaperLib.AlgebraicGeometry.Birational.not_isEpsLcFanoType_spec_polynomial`,
  `PaperLib.AlgebraicGeometry.Birational.bab_sharpness_weightedProjPlane_eps_zero`,
  `PaperLib.AlgebraicGeometry.Birational.bab_sharpness_hirzebruch_eps_zero`,
  `PaperLib.AlgebraicGeometry.Birational.exists_isEpsLcFano_and_not_rat`: base cases in Lean with
  standard axioms, sharpness counterexamples, and `[Nontrivial]` witnesses.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace PaperLib.AlgebraicGeometry.Birational

noncomputable section

/-! ### Part 1: $\varepsilon$-lc Fano Variety Hierarchy -/

namespace Scheme

section FanoDefinitions

variable (k : Type u) [Field k] (d : ℕ) (ε : ℝ)

/-- A $k$-scheme $X$ is **$d$-dimensional $\varepsilon$-lc Fano-type** (weakly $\varepsilon$-lc log
Fano) if $X$ is a normal projective variety over $k$ of dimension $d$ admitting a canonical divisor
$K_X$ and an effective $\mathbb{R}$-boundary $B \ge 0$ such that $(X, B)$ is $\varepsilon$-lc and
$-(K_X + B)$ is $\mathbb{R}$-nef and $\mathbb{R}$-big. -/
@[expose] def IsEpsLcFanoType (X : Scheme.{u}) [X.Over (Spec (.of k))] : Prop :=
  ∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
    X.varietyDim k = d ∧
    ∃ (K_X : SchemeWeilDivisor X) (B : SchemeRealWeilDivisor X),
      SchemeWeilDivisor.IsEpsLogCanonical k ε K_X B ∧
      SchemeRealWeilDivisor.IsRNef (-(WeilDivisor.toRealWeilDivisor K_X + B)) ∧
      SchemeRealWeilDivisor.IsRBig (-(WeilDivisor.toRealWeilDivisor K_X + B))

/-- Definitional unfolding of `Scheme.IsEpsLcFanoType`. -/
theorem isEpsLcFanoType_def (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    IsEpsLcFanoType k d ε X =
      (∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
        X.varietyDim k = d ∧
        ∃ (K_X : SchemeWeilDivisor X) (B : SchemeRealWeilDivisor X),
          SchemeWeilDivisor.IsEpsLogCanonical k ε K_X B ∧
          SchemeRealWeilDivisor.IsRNef (-(WeilDivisor.toRealWeilDivisor K_X + B)) ∧
          SchemeRealWeilDivisor.IsRBig (-(WeilDivisor.toRealWeilDivisor K_X + B))) := rfl

/-- Characterization of `Scheme.IsEpsLcFanoType` in terms of an $\varepsilon$-lc pair $(X, B)$
with $-(K_X + B)$ $\mathbb{R}$-nef and $\mathbb{R}$-big. -/
@[grind =]
theorem isEpsLcFanoType_iff (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    IsEpsLcFanoType k d ε X ↔
      ∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
        X.varietyDim k = d ∧
        ∃ (K_X : SchemeWeilDivisor X) (B : SchemeRealWeilDivisor X),
          SchemeWeilDivisor.IsEpsLogCanonical k ε K_X B ∧
          SchemeRealWeilDivisor.IsRNef (-(WeilDivisor.toRealWeilDivisor K_X + B)) ∧
          SchemeRealWeilDivisor.IsRBig (-(WeilDivisor.toRealWeilDivisor K_X + B)) := Iff.rfl

/-- A $k$-scheme $X$ is **$d$-dimensional $\varepsilon$-lc log Fano** if $X$ is a normal projective
variety over $k$ of dimension $d$ admitting a canonical divisor $K_X$ and an effective
$\mathbb{R}$-boundary $B \ge 0$ such that $(X, B)$ is $\varepsilon$-lc and $-(K_X + B)$ is
$\mathbb{R}$-ample. -/
@[expose] def IsEpsLcLogFano (X : Scheme.{u}) [X.Over (Spec (.of k))] : Prop :=
  ∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
    X.varietyDim k = d ∧
    ∃ (K_X : SchemeWeilDivisor X) (B : SchemeRealWeilDivisor X),
      SchemeWeilDivisor.IsEpsLogCanonical k ε K_X B ∧
      SchemeRealWeilDivisor.IsRAmple (-(WeilDivisor.toRealWeilDivisor K_X + B))

/-- Definitional unfolding of `Scheme.IsEpsLcLogFano`. -/
theorem isEpsLcLogFano_def (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    IsEpsLcLogFano k d ε X =
      (∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
        X.varietyDim k = d ∧
        ∃ (K_X : SchemeWeilDivisor X) (B : SchemeRealWeilDivisor X),
          SchemeWeilDivisor.IsEpsLogCanonical k ε K_X B ∧
          SchemeRealWeilDivisor.IsRAmple (-(WeilDivisor.toRealWeilDivisor K_X + B))) := rfl

/-- Characterization of `Scheme.IsEpsLcLogFano` in terms of an $\varepsilon$-lc pair $(X, B)$
with $-(K_X + B)$ $\mathbb{R}$-ample. -/
@[grind =]
theorem isEpsLcLogFano_iff (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    IsEpsLcLogFano k d ε X ↔
      ∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
        X.varietyDim k = d ∧
        ∃ (K_X : SchemeWeilDivisor X) (B : SchemeRealWeilDivisor X),
          SchemeWeilDivisor.IsEpsLogCanonical k ε K_X B ∧
          SchemeRealWeilDivisor.IsRAmple (-(WeilDivisor.toRealWeilDivisor K_X + B)) := Iff.rfl

/-- A $k$-scheme $X$ is **$d$-dimensional $\varepsilon$-lc weak Fano** if $X$ is a normal
projective variety over $k$ of dimension $d$ with $(X, 0)$ $\varepsilon$-lc and $-K_X$
$\mathbb{R}$-nef and $\mathbb{R}$-big. -/
@[expose] def IsEpsLcWeakFano (X : Scheme.{u}) [X.Over (Spec (.of k))] : Prop :=
  ∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
    X.varietyDim k = d ∧
    ∃ K_X : SchemeWeilDivisor X,
      SchemeWeilDivisor.IsEpsLogCanonical k ε K_X 0 ∧
      SchemeRealWeilDivisor.IsRNef (-WeilDivisor.toRealWeilDivisor K_X) ∧
      SchemeRealWeilDivisor.IsRBig (-WeilDivisor.toRealWeilDivisor K_X)

/-- Definitional unfolding of `Scheme.IsEpsLcWeakFano`. -/
theorem isEpsLcWeakFano_def (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    IsEpsLcWeakFano k d ε X =
      (∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
        X.varietyDim k = d ∧
        ∃ K_X : SchemeWeilDivisor X,
          SchemeWeilDivisor.IsEpsLogCanonical k ε K_X 0 ∧
          SchemeRealWeilDivisor.IsRNef (-WeilDivisor.toRealWeilDivisor K_X) ∧
          SchemeRealWeilDivisor.IsRBig (-WeilDivisor.toRealWeilDivisor K_X)) := rfl

/-- Characterization of `Scheme.IsEpsLcWeakFano` in terms of an $\varepsilon$-lc zero-boundary
pair $(X, 0)$ with $-K_X$ $\mathbb{R}$-nef and $\mathbb{R}$-big. -/
@[grind =]
theorem isEpsLcWeakFano_iff (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    IsEpsLcWeakFano k d ε X ↔
      ∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
        X.varietyDim k = d ∧
        ∃ K_X : SchemeWeilDivisor X,
          SchemeWeilDivisor.IsEpsLogCanonical k ε K_X 0 ∧
          SchemeRealWeilDivisor.IsRNef (-WeilDivisor.toRealWeilDivisor K_X) ∧
          SchemeRealWeilDivisor.IsRBig (-WeilDivisor.toRealWeilDivisor K_X) := Iff.rfl

/-- A $k$-scheme $X$ is a **$d$-dimensional $\varepsilon$-lc Fano variety** if $X$ is a normal
projective variety over $k$ of dimension $d$ with $(X, 0)$ $\varepsilon$-lc and $-K_X$
$\mathbb{R}$-ample. -/
@[expose] def IsEpsLcFano (X : Scheme.{u}) [X.Over (Spec (.of k))] : Prop :=
  ∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
    X.varietyDim k = d ∧
    ∃ K_X : SchemeWeilDivisor X,
      SchemeWeilDivisor.IsEpsLogCanonical k ε K_X 0 ∧
      SchemeRealWeilDivisor.IsRAmple (-WeilDivisor.toRealWeilDivisor K_X)

/-- Definitional unfolding of `Scheme.IsEpsLcFano`. -/
theorem isEpsLcFano_def (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    IsEpsLcFano k d ε X =
      (∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
        X.varietyDim k = d ∧
        ∃ K_X : SchemeWeilDivisor X,
          SchemeWeilDivisor.IsEpsLogCanonical k ε K_X 0 ∧
          SchemeRealWeilDivisor.IsRAmple (-WeilDivisor.toRealWeilDivisor K_X)) := rfl

/-- Characterization of `Scheme.IsEpsLcFano` in terms of an $\varepsilon$-lc zero-boundary pair
$(X, 0)$ with $-K_X$ $\mathbb{R}$-ample. -/
@[grind =]
theorem isEpsLcFano_iff (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    IsEpsLcFano k d ε X ↔
      ∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
        X.varietyDim k = d ∧
        ∃ K_X : SchemeWeilDivisor X,
          SchemeWeilDivisor.IsEpsLogCanonical k ε K_X 0 ∧
          SchemeRealWeilDivisor.IsRAmple (-WeilDivisor.toRealWeilDivisor K_X) := Iff.rfl

variable {k d ε}

/-- Every $\varepsilon$-lc log Fano variety is $\varepsilon$-lc Fano-type. -/
theorem IsEpsLcLogFano.isEpsLcFanoType {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEpsLcLogFano k d ε X) : IsEpsLcFanoType k d ε X :=
  let ⟨hI, hN, hNoeth, hP, hdim, K_X, B, heps, hamp⟩ := h
  ⟨hI, hN, hNoeth, hP, hdim, K_X, B, heps, hamp.isRNef, hamp.isRBig⟩

/-- Every $\varepsilon$-lc Fano variety is $\varepsilon$-lc log Fano (with $B = 0$). -/
theorem IsEpsLcFano.isEpsLcLogFano {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEpsLcFano k d ε X) : IsEpsLcLogFano k d ε X :=
  let ⟨hI, hN, hNoeth, hP, hdim, K_X, heps, hamp⟩ := h
  ⟨hI, hN, hNoeth, hP, hdim, K_X, 0, heps, by simpa using hamp⟩

/-- Every $\varepsilon$-lc Fano variety is $\varepsilon$-lc weak Fano. -/
theorem IsEpsLcFano.isEpsLcWeakFano {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEpsLcFano k d ε X) : IsEpsLcWeakFano k d ε X :=
  let ⟨hI, hN, hNoeth, hP, hdim, K_X, heps, hamp⟩ := h
  ⟨hI, hN, hNoeth, hP, hdim, K_X, heps, hamp.isRNef, hamp.isRBig⟩

/-- Every $\varepsilon$-lc weak Fano variety is $\varepsilon$-lc Fano-type (with $B = 0$). -/
theorem IsEpsLcWeakFano.isEpsLcFanoType {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEpsLcWeakFano k d ε X) : IsEpsLcFanoType k d ε X :=
  let ⟨hI, hN, hNoeth, hP, hdim, K_X, heps, hnef, hbig⟩ := h
  ⟨hI, hN, hNoeth, hP, hdim, K_X, 0, heps, by simpa using hnef, by simpa using hbig⟩

/-- Every $\varepsilon$-lc Fano variety is $\varepsilon$-lc Fano-type. -/
theorem IsEpsLcFano.isEpsLcFanoType {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEpsLcFano k d ε X) : IsEpsLcFanoType k d ε X :=
  h.isEpsLcLogFano.isEpsLcFanoType

/-- Antitonicity of `IsEpsLcFanoType` in $\varepsilon$: $\varepsilon_1 \le \varepsilon_2$ implies
every $\varepsilon_2$-lc Fano-type variety is $\varepsilon_1$-lc Fano-type. -/
theorem IsEpsLcFanoType.anti_eps {ε₁ ε₂ : ℝ} {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEpsLcFanoType k d ε₂ X) (hle : ε₁ ≤ ε₂) : IsEpsLcFanoType k d ε₁ X :=
  let ⟨hI, hN, hNoeth, hP, hdim, K_X, B, heps, hnef, hbig⟩ := h
  ⟨hI, hN, hNoeth, hP, hdim, K_X, B, heps.anti_eps k hle, hnef, hbig⟩

/-- Antitonicity of `IsEpsLcLogFano` in $\varepsilon$. -/
theorem IsEpsLcLogFano.anti_eps {ε₁ ε₂ : ℝ} {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEpsLcLogFano k d ε₂ X) (hle : ε₁ ≤ ε₂) : IsEpsLcLogFano k d ε₁ X :=
  let ⟨hI, hN, hNoeth, hP, hdim, K_X, B, heps, hamp⟩ := h
  ⟨hI, hN, hNoeth, hP, hdim, K_X, B, heps.anti_eps k hle, hamp⟩

/-- Antitonicity of `IsEpsLcWeakFano` in $\varepsilon$. -/
theorem IsEpsLcWeakFano.anti_eps {ε₁ ε₂ : ℝ} {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEpsLcWeakFano k d ε₂ X) (hle : ε₁ ≤ ε₂) : IsEpsLcWeakFano k d ε₁ X :=
  let ⟨hI, hN, hNoeth, hP, hdim, K_X, heps, hnef, hbig⟩ := h
  ⟨hI, hN, hNoeth, hP, hdim, K_X, heps.anti_eps k hle, hnef, hbig⟩

/-- Antitonicity of `IsEpsLcFano` in $\varepsilon$. -/
theorem IsEpsLcFano.anti_eps {ε₁ ε₂ : ℝ} {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEpsLcFano k d ε₂ X) (hle : ε₁ ≤ ε₂) : IsEpsLcFano k d ε₁ X :=
  let ⟨hI, hN, hNoeth, hP, hdim, K_X, heps, hamp⟩ := h
  ⟨hI, hN, hNoeth, hP, hdim, K_X, heps.anti_eps k hle, hamp⟩

end FanoDefinitions

end Scheme

/-! ### Part 2: Canonical Birkar BAB Megatheorem Pillar -/

section Pillar

/-- **Birkar's Borisov–Alexeev–Borisov (BAB) Boundedness Theorem** (Birkar 2021, *Ann. of Math.*
193(2), 347–405, Theorem 1.1): over an algebraically closed field $k$ of characteristic zero, for
every dimension $d \in \mathbb{N}$ and every positive real number $\varepsilon > 0$, the normal
projective $d$-dimensional varieties $X / k$ admitting a boundary $B \ge 0$ with $(X, B)$
$\varepsilon$-lc and $-(K_X + B)$ $\mathbb{R}$-nef and $\mathbb{R}$-big form a bounded family. -/
megatheorem birkar_bab_bounded_epsLcFanoType (k : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Scheme.IsBoundedFamily k (fun X _ ↦ Scheme.IsEpsLcFanoType k d ε X)

end Pillar

/-! ### Part 3: Standard `@[megatheorem_corollary]` Consequences of BAB -/

section Corollaries

variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

/-- $d$-dimensional $\varepsilon$-lc log Fano varieties ($\varepsilon > 0$) over an algebraically
closed field of characteristic zero form a bounded family. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_epsLcLogFano (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Scheme.IsBoundedFamily k (fun X _ ↦ Scheme.IsEpsLcLogFano k d ε X) :=
  (birkar_bab_bounded_epsLcFanoType k d hε).mono fun _ _ h ↦ h.isEpsLcFanoType

/-- $d$-dimensional $\varepsilon$-lc weak Fano varieties ($\varepsilon > 0$) over an algebraically
closed field of characteristic zero form a bounded family. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_epsLcWeakFano (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Scheme.IsBoundedFamily k (fun X _ ↦ Scheme.IsEpsLcWeakFano k d ε X) :=
  (birkar_bab_bounded_epsLcFanoType k d hε).mono fun _ _ h ↦ h.isEpsLcFanoType

/-- $d$-dimensional $\varepsilon$-lc Fano varieties ($\varepsilon > 0$) over an algebraically closed
field of characteristic zero form a bounded family. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_epsLcFano (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Scheme.IsBoundedFamily k (fun X _ ↦ Scheme.IsEpsLcFano k d ε X) :=
  (birkar_bab_bounded_epsLcFanoType k d hε).mono fun _ _ h ↦ h.isEpsLcFanoType

/-- $d$-dimensional canonical ($1$-lc) Fano-type varieties over an algebraically closed field of
characteristic zero form a bounded family. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_canonical_fanoType (d : ℕ) :
    Scheme.IsBoundedFamily k (fun X _ ↦ Scheme.IsEpsLcFanoType k d 1 X) :=
  birkar_bab_bounded_epsLcFanoType k d zero_lt_one

/-- $d$-dimensional canonical ($1$-lc) Fano varieties (including smooth and terminal Fano
varieties) over an algebraically closed field of characteristic zero form a bounded family. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_canonical_fano (d : ℕ) :
    Scheme.IsBoundedFamily k (fun X _ ↦ Scheme.IsEpsLcFano k d 1 X) :=
  birkar_bab_bounded_epsLcFano k d zero_lt_one

/-- $\varepsilon$-lc Fano-type varieties of dimension at most $d$ ($\varepsilon > 0$) over an
algebraically closed field of characteristic zero form a bounded family. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_epsLcFanoType_le_dim (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Scheme.IsBoundedFamily k
      (fun X _ ↦ ∃ n ≤ d, Scheme.IsEpsLcFanoType k n ε X) := by
  have hfin := Scheme.isBoundedFamily_finset_biUnion (k := k) (s := Finset.range (d + 1))
    (P := fun n X _ ↦ Scheme.IsEpsLcFanoType k n ε X)
    (fun n _ ↦ birkar_bab_bounded_epsLcFanoType k n hε)
  exact (Scheme.isBoundedFamily_congr fun X _ ↦
    ⟨fun ⟨n, hn, hX⟩ ↦ ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hX⟩,
     fun ⟨n, hn, hX⟩ ↦ ⟨n, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), hX⟩⟩).mpr hfin

/-- $\varepsilon$-lc log Fano varieties of dimension at most $d$ ($\varepsilon > 0$) form a bounded
family. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_epsLcLogFano_le_dim (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Scheme.IsBoundedFamily k
      (fun X _ ↦ ∃ n ≤ d, Scheme.IsEpsLcLogFano k n ε X) :=
  (birkar_bab_bounded_epsLcFanoType_le_dim k d hε).mono fun _ _ ⟨n, hn, h⟩ ↦
    ⟨n, hn, h.isEpsLcFanoType⟩

/-- $\varepsilon$-lc Fano varieties of dimension at most $d$ ($\varepsilon > 0$) form a bounded
family. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_epsLcFano_le_dim (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Scheme.IsBoundedFamily k
      (fun X _ ↦ ∃ n ≤ d, Scheme.IsEpsLcFano k n ε X) :=
  (birkar_bab_bounded_epsLcFanoType_le_dim k d hε).mono fun _ _ ⟨n, hn, h⟩ ↦
    ⟨n, hn, h.isEpsLcFanoType⟩

/-- Boundedness transfers to any stronger singularity threshold
$\varepsilon_2 \ge \varepsilon_1 > 0$. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_epsLcFanoType_of_le (d : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hle : ε₁ ≤ ε₂) :
    Scheme.IsBoundedFamily k (fun X _ ↦ Scheme.IsEpsLcFanoType k d ε₂ X) :=
  (birkar_bab_bounded_epsLcFanoType k d hε₁).mono fun _ _ h ↦ h.anti_eps hle

/-- Any subclass $Q$ of $d$-dimensional $\varepsilon$-lc Fano-type varieties ($\varepsilon > 0$)
forms a bounded family. -/
@[megatheorem_corollary]
theorem birkar_bab_bounded_epsLcFanoType_subclass (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (Q : ∀ (X : Scheme.{u}), [X.Over (Spec (.of k))] → Prop)
    (hQ : ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))], Q X → Scheme.IsEpsLcFanoType k d ε X) :
    Scheme.IsBoundedFamily k Q :=
  (birkar_bab_bounded_epsLcFanoType k d hε).mono hQ

end Corollaries

/-! ### Part 4: Unmarked Base Cases (under standard Lean axioms), Sharpness Counterexamples, and
Witnesses -/

section StandardAxiomsBaseCasesAndSharpness

/-- **Base Case (under standard Lean axioms) 1 ($\mathrm{Spec}\,k$)**: over any field $k$,
$\mathrm{Spec}\,k$ is a
$0$-dimensional $\varepsilon$-lc Fano variety for every $\varepsilon \le 1$. -/
theorem isEpsLcFano_spec_self (k : Type u) [Field k] {ε : ℝ} (hε : ε ≤ 1) :
    Scheme.IsEpsLcFano k 0 ε (Spec (.of k)) := by
  have hbase := PaperLib.AlgebraicGeometry.Birational.bchm_baseCase_spec_self k
  have hP : (Spec (.of k)).IsProjectiveOver k := by
    have hP1 : (projectiveLine k).IsProjectiveOver k :=
      (TauCeti.SymmetricAlgebra.instIsSmoothProjectiveVarietyOverProj k
        (Fin 2 → k)).toIsProjectiveOver
    have hspec : (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
      change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k))
      simp [Algebra.algebraMap_self]
    have : (projectiveLine.infinitySection k).IsOver (Spec (.of k)) :=
      ⟨by rw [projectiveLine.infinitySection_over, hspec]⟩
    exact Scheme.IsProjectiveOver.of_isClosedImmersion k (projectiveLine.infinitySection k)
  have hnorm : IsNormalScheme (Spec (.of k)) := by
    have : ∀ x : Spec (.of k), UniqueFactorizationMonoid ((Spec (.of k)).presheaf.stalk x) :=
      fun x ↦ by
        have : x.asIdeal.IsPrime := x.isPrime
        let e := (Spec.stalkIso (.of k) x).commRingCatIsoToRingEquiv
        have : IsPrincipalIdealRing ((Spec (.of k)).presheaf.stalk x) :=
          IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
        infer_instance
    exact isNormalScheme_of_uniqueFactorizationMonoid_stalk
  have hamp : SchemeRealWeilDivisor.IsRAmple
      (-WeilDivisor.toRealWeilDivisor (0 : SchemeWeilDivisor (Spec (.of k)))) := by
    have h1 : ((0 : Scheme.CartierDivisor (Spec (.of k))).toLineBundleClass).IsAmple := by
      rw [Scheme.CartierDivisor.toLineBundleClass_zero]; exact LineBundleClass.isAmple_one
    have h0 : WeilDivisor.toRealWeilDivisor
        (0 : Scheme.CartierDivisor (Spec (.of k))).toWeilDivisor = 0 := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_zero, map_zero]
    simpa [map_zero, h0] using SchemeRealWeilDivisor.isRAmple_of_isAmple h1
  exact ⟨inferInstance, hnorm, inferInstance, hP, Scheme.varietyDim_spec_self k, 0,
    hbase.2.1.anti_eps k hε, hamp⟩

/-- **Base Case (under standard Lean axioms) 2 (Full BAB in Dimension $d = 0$)**: over any
algebraically closed field
$k$ (of arbitrary characteristic) and any $\varepsilon \in \mathbb{R}$, every $0$-dimensional
$\varepsilon$-lc Fano-type variety is $k$-isomorphic to $\mathrm{Spec}\,k$, so the class of
$0$-dimensional $\varepsilon$-lc Fano-type varieties forms a bounded family in Lean with standard
axioms. -/
theorem isBoundedFamily_epsLcFanoType_dim_zero (k : Type u) [Field k] [IsAlgClosed k] (ε : ℝ) :
    Scheme.IsBoundedFamily k (fun X _ ↦ Scheme.IsEpsLcFanoType k 0 ε X) := by
  refine (Scheme.isBoundedFamily_spec k).mono fun X _ hX ↦ ?_
  obtain ⟨_, _, _, hP, hdim0, _⟩ := hX
  have hV : X.IsVarietyOver k :=
    ((Scheme.isProjectiveVarietyOver_iff_isIntegral_and_isProjectiveOver k).mpr
      ⟨inferInstance, hP⟩).toIsVarietyOver
  have hfin : IsFinite (X ↘ Spec (.of k)) :=
    ((Scheme.tfae_isProperVarietyOver_isQuasiAffineVarietyOver k X).out 4 3).mp hdim0
  have hPA : X.IsProperVarietyOver k ∧ X.IsAffineVarietyOver k :=
    ((Scheme.tfae_isProperVarietyOver_isQuasiAffineVarietyOver k X).out 4 2).mp hdim0
  have haff : IsAffine X := hPA.2.toIsAffine
  let A := Γ(X, ⊤)
  let _ : Algebra k A := (Scheme.Modules.baseRingToGlobalSections k X).toAlgebra
  have hdom : IsDomain A := inferInstance
  have hbase_eq : Scheme.Modules.baseRingToGlobalSections k X =
      (X ↘ Spec (.of k)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom :=
    RingHom.ext fun r ↦ Scheme.Modules.baseRingToGlobalSections_apply k X r
  have hfinMod : Module.Finite k A := by
    have h1 : (X ↘ Spec (.of k)).appTop.hom.Finite := (X ↘ Spec (.of k)).finite_appTop
    have h2 : (Scheme.ΓSpecIso (.of k)).inv.hom.Finite :=
      RingHom.Finite.of_surjective _
        (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective
    have hA_fin : (algebraMap k A).Finite := by
      rw [RingHom.algebraMap_toAlgebra, hbase_eq]
      exact h1.comp h2
    exact RingHom.finite_algebraMap.mp hA_fin
  have halg : Algebra.IsIntegral k A := Algebra.IsIntegral.of_finite k A
  have hbi : Function.Bijective (algebraMap k A) :=
    ⟨(algebraMap k A).injective, fun a ↦ by
      have hint : IsIntegral k a := halg.isIntegral a
      obtain ⟨p, hp_monic, hp_eval⟩ := hint
      have hp_ne : p ≠ 0 := hp_monic.ne_zero
      induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
      | _ n ih =>
        have hpos : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
          rw [hn0] at hn
          rw [Polynomial.eq_C_of_natDegree_eq_zero hn] at hp_monic hp_eval
          rw [Polynomial.Monic, Polynomial.leadingCoeff_C] at hp_monic
          rw [hp_monic, map_one, Polynomial.eval₂_one] at hp_eval
          exact one_ne_zero hp_eval
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
          rw [Polynomial.degree_eq_natDegree hp_ne, hn]; exact_mod_cast hpos.ne')
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
        have hq_monic : q.Monic := by
          have hlin : (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C c
          rw [hq] at hp_monic
          exact hlin.of_mul_monic_left hp_monic
        have hmul0 : (a - algebraMap k A c) * Polynomial.aeval a q = 0 := by
          have h1 := congrArg (Polynomial.aeval a) hq
          rw [Polynomial.aeval_def, hp_eval, map_mul, map_sub, Polynomial.aeval_X,
            Polynomial.aeval_C] at h1
          exact h1.symm
        rcases mul_eq_zero.mp hmul0 with hlin0 | hq0
        · exact ⟨c, (sub_eq_zero.mp hlin0).symm⟩
        · have hq_deg : q.natDegree < n := by
            have hdeg_add : p.natDegree =
                (Polynomial.X - Polynomial.C c).natDegree + q.natDegree := by
              rw [hq, Polynomial.natDegree_mul
                (Polynomial.monic_X_sub_C c).ne_zero hq_monic.ne_zero]
            rw [Polynomial.natDegree_X_sub_C] at hdeg_add; omega
          exact ih q.natDegree hq_deg q hq_monic hq0 hq_monic.ne_zero rfl⟩
  let eRing : CommRingCat.of k ≅ Γ(X, ⊤) :=
    (RingEquiv.ofBijective (algebraMap k A) hbi).toCommRingCatIso
  let eSpec : Spec (.of k) ≅ X := (Scheme.Spec.mapIso eRing.op).symm ≪≫ X.isoSpec.symm
  refine ⟨eSpec, ?_⟩
  have hspec : (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k))
    simp [Algebra.algebraMap_self]
  have heRing_hom : eRing.hom = (Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop := by
    ext r
    change algebraMap k A r = _
    rw [RingHom.algebraMap_toAlgebra]
    exact Scheme.Modules.baseRingToGlobalSections_apply k X r
  rw [hspec]
  change Spec.map eRing.inv ≫ X.isoSpec.inv ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))
  rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp,
    ← heRing_hom, Iso.hom_inv_id]
  exact Spec.map_id (CommRingCat.of k)

/-- **Base Case (under standard Lean axioms) 3 (Dimension $d = 1$ on $\mathbb{P}^1_k$)**: over any
field $k$ and any
$\varepsilon \le 1$, the projective line $\mathbb{P}^1_k$ is a $1$-dimensional $\varepsilon$-lc Fano
variety. -/
theorem isEpsLcFano_projectiveLine (k : Type u) [Field k] {ε : ℝ} (hε : ε ≤ 1) :
    Scheme.IsEpsLcFano k 1 ε (projectiveLine k) := by
  have hP : (projectiveLine k).IsProjectiveOver k :=
    (TauCeti.SymmetricAlgebra.instIsSmoothProjectiveVarietyOverProj k
      (Fin 2 → k)).toIsProjectiveOver
  have hdim : (projectiveLine k).varietyDim k = 1 := by
    change (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))).varietyDim k = 1
    rw [TauCeti.SymmetricAlgebra.varietyDim_proj, Module.finrank_fin_fun]
  have heps : SchemeWeilDivisor.IsEpsLogCanonical k ε (projectiveLineCanonicalDivisor k) 0 :=
    (isEpsLogCanonical_projectiveLine_of_forall_le k le_rfl (fun _ ↦ by simp)).anti_eps k hε
  have hamp : SchemeRealWeilDivisor.IsRAmple
      (-WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k)) := by
    have : ∀ x : projectiveLine k,
        UniqueFactorizationMonoid ((projectiveLine k).presheaf.stalk x) := fun x ↦ by
      have hx : x ∈ Set.range (projectiveLine.polynomialChartι k 0) ∪
          Set.range (projectiveLine.polynomialChartι k 1) := by
        rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]; trivial
      have hpir : ∀ (i : Fin 2) (y : Spec (.of k[X])),
          projectiveLine.polynomialChartι k i y = x →
          IsPrincipalIdealRing ((projectiveLine k).presheaf.stalk x) := fun i y hy ↦ by
        subst hy
        have : y.asIdeal.IsPrime := y.isPrime
        let e₁ := (Spec.stalkIso (.of k[X]) y).commRingCatIsoToRingEquiv
        have : IsPrincipalIdealRing ((Spec (.of k[X])).presheaf.stalk y) :=
          IsPrincipalIdealRing.of_surjective e₁.symm.toRingHom e₁.symm.surjective
        let e₂ :=
          (asIso ((projectiveLine.polynomialChartι k i).stalkMap y)).commRingCatIsoToRingEquiv
        exact IsPrincipalIdealRing.of_surjective e₂.symm.toRingHom e₂.symm.surjective
      have : IsPrincipalIdealRing ((projectiveLine k).presheaf.stalk x) := by
        rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
        · exact hpir 0 y hy
        · exact hpir 1 y hy
      infer_instance
    have hP' := SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial
      (-projectiveLineCanonicalDivisor k)
    let C := hP'.cartierDivisorOfIsNormalScheme
    have hC : C.toWeilDivisor = -projectiveLineCanonicalDivisor k :=
      SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP'
    have hdeg_inf : (projectiveLine k ↘ Spec (.of k)).residueDegree
        (projectiveLineInfinityCodimOne k : projectiveLine k) = 1 := by
      have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k)
        (x := (projectiveLineInfinityCodimOne k : projectiveLine k))
      have h2 : (projectiveLineCodimOneEquivPlace k
          (projectiveLineInfinityCodimOne k)).degree = 1 := by
        rw [projectiveLineCodimOneEquivPlace_infinity]; exact TauCeti.Place.degree_infty k
      have h3 : (projectiveLineCodimOneEquivPlace k
          (projectiveLineInfinityCodimOne k)).degree =
          ((projectiveLine k).toPlace (k := k)
            (projectiveLineInfinityCodimOne k : projectiveLine k)).degree :=
        projectiveLineCodimOneEquivPlace_degree k (projectiveLineInfinityCodimOne k)
      omega
    have hdegC : C.toLineBundleClass.eulerDegree k = 2 := by
      rw [Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := k)
        (Scheme.IsCurveOver.coheight_le_one (k := k)) C,
        Scheme.CartierDivisor.relativeDegree_apply, hC, projectiveLineCanonicalDivisor_def,
        map_neg, map_zsmul, SchemeWeilDivisor.relativeDegree_ofPoint, hdeg_inf]
      norm_num
    have hcls : C.toLineBundleClass =
        LineBundleClass.mk
          (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 1,
            inferInstance⟩ : InvertibleSheaf (projectiveLine k)) ^ 2 := by
      apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
      have _ : ∀ y : CodimensionOnePoint (projectiveLine k),
          IsDiscreteValuationRing ((projectiveLine k).presheaf.stalk (y : projectiveLine k)) :=
        isDiscreteValuationRing_stalk_of_smooth (X := projectiveLine k) k
      have _ : Fact (∀ y : projectiveLine k, Order.coheight y ≤ 1) :=
        ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
      simp only [Function.comp_apply, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, hdegC,
        ← zpow_natCast, LineBundleClass.eulerDegree_zpow, LineBundleClass.eulerDegree_mk,
        projectiveLine.eulerDegree_twistingSheaf]
      norm_num
    have hC_amp : C.toLineBundleClass.IsAmple := by
      rw [hcls]
      exact (projectiveLine.isAmple_twistingSheaf_one k).pow (by decide)
    have hreal : WeilDivisor.toRealWeilDivisor C.toWeilDivisor =
        -WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) := by
      rw [hC, map_neg]
    rw [← hreal]
    exact SchemeRealWeilDivisor.isRAmple_of_isAmple hC_amp
  exact ⟨inferInstance, inferInstance, Scheme.IsCurveOver.isNoetherian k (projectiveLine k), hP,
    hdim, projectiveLineCanonicalDivisor k, heps, hamp⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 1 (Non-proper schemes fail Fano-type and
boundedness)**:
$\mathbb{A}^1_k = \mathrm{Spec}\,k[X]$ is neither $\varepsilon$-lc Fano-type nor proper over
$\mathrm{Spec}\,k$, so any class containing $\mathbb{A}^1_k$ fails `Scheme.IsBoundedFamily k`. -/
@[simp]
theorem not_isEpsLcFanoType_spec_polynomial (k : Type u) [Field k] (d : ℕ) (ε : ℝ) :
    ¬ Scheme.IsEpsLcFanoType k d ε (Spec (.of k[X])) := fun ⟨_, _, _, hP, _⟩ ↦
  Scheme.not_isProper_spec_polynomial k hP.isProper

/-- **Sharpness (under standard Lean axioms) Counterexample 2 ($\varepsilon = 0$ fails BAB on
weighted projective
planes $\mathbb{P}(1, 1, m)$)**: dropping the uniform positive threshold $\varepsilon > 0$ allows
the klt Fano surfaces $\mathbb{P}(1, 1, m)$ ($m \ge 3$, $\mathrm{mld} = 2/m > 0$) with
simultaneously unbounded anticanonical volume $(m + 2)^2 / m$, Cartier index $m / \gcd(m, 2)$, and
anticanonical section count $\dim_k H^0(\mathbb{P}(1, 1, m), \mathcal{O}(m + 2)) = m + 6$. -/
theorem bab_sharpness_weightedProjPlane_eps_zero (k : Type u) [Field k] (V : ℝ) (N : ℕ) :
    ∃ m : ℕ, 3 ≤ m ∧ 0 < weightedProjPlaneMld m ∧
      V < weightedProjPlaneAnticanonicalVol m ∧
      N < weightedProjPlaneCartierIndex m ∧
      N < Module.finrank k (weightedProjPlaneGradedSubmodule k m (m + 2)) := by
  obtain ⟨m, hm, hmld, hV, hI, hD⟩ := weightedProjPlane_unbounded_of_pos_mld V N N
  exact ⟨m, hm, hmld, hV, hI, hD k⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 3 ($\varepsilon = 0$ fails BAB on smooth
Hirzebruch log
Fano pairs)**: dropping $\varepsilon > 0$ allows the smooth klt log Fano surfaces
$(\mathbb{F}_m, (1 - 1/m) C_0)$ ($m \ge 1$, $\mathrm{mld} = 1/m > 0$) with ample log-anticanonical
pairings yet unbounded log-anticanonical volume $m + 4 + 3/m$ and negative section
self-intersection $C_0^2 = -m \to -\infty$. -/
theorem bab_sharpness_hirzebruch_eps_zero (V : ℝ) (B : ℤ) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < hirzebruchLogMld m ∧
      0 < AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm (m : ℝ)
        (hirzebruchLogAnticanonical m) AlgebraicGeometry.ProjectiveBundle.ruledSectionClass ∧
      0 < AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm (m : ℝ)
        (hirzebruchLogAnticanonical m) AlgebraicGeometry.ProjectiveBundle.ruledFibreClass ∧
      V < AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm (m : ℝ)
        (hirzebruchLogAnticanonical m) (hirzebruchLogAnticanonical m) ∧
      AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm (m : ℤ)
        AlgebraicGeometry.ProjectiveBundle.ruledSectionClass
        AlgebraicGeometry.ProjectiveBundle.ruledSectionClass < B :=
  hirzebruch_log_fano_unbounded_of_pos_mld V B

/-- Domain-authentic `[Nontrivial]` positive and negative witnesses for `IsEpsLcFano` and
`IsEpsLcFanoType` over $\mathbb{Q}$ in dimension $1$: $\mathbb{P}^1_{\mathbb{Q}}$ satisfies
`IsEpsLcFano ℚ 1 1` while $\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X]$ fails
`IsEpsLcFanoType ℚ 1 1`. -/
theorem exists_isEpsLcFano_and_not_rat :
    Scheme.IsEpsLcFano ℚ 1 1 (projectiveLine ℚ) ∧
    ¬ Scheme.IsEpsLcFanoType ℚ 1 1 (Spec (.of ℚ[X])) :=
  ⟨isEpsLcFano_projectiveLine ℚ le_rfl, not_isEpsLcFanoType_spec_polynomial ℚ 1 1⟩

end StandardAxiomsBaseCasesAndSharpness

end

end PaperLib.AlgebraicGeometry.Birational
