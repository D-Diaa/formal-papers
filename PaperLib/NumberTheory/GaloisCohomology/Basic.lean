module

public import PaperLib.NumberTheory.GaloisCohomology.Defs
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.Invariants

/-!
# Short Exact Sequences, Inflation–Restriction, Shapiro Coinduction, and Cyclic/Maschke Reductions

This module develops homological dévissage tools for low-degree group cohomology invariants, Tate
local duality, and local and global Euler–Poincaré characteristic classes on canonical Mathlib
representations `A : Rep k G`:

1. **Short exact sequences and $2$-out-of-$3$ closure**: finite-dimensionality of subobjects and
   quotients, vector-space dimension additivity, nine-term long-exact-sequence additivity of
   `GaloisCohomology.localEulerPoincareChar` when $H^2(G, X_2) \to H^2(G, X_3)$ is surjective (in
   particular when $H^3(G, X_1) = 0$), and full $2$-out-of-$3$ closure of
   `GaloisCohomology.SatisfiesLocalEulerPoincare`.
2. **Inflation–restriction in degree $1$**: finite-dimensionality of inflated cohomology and the
   exact-sequence dimension identity
   $\dim_k H^1(G / S, A^S) + \dim_k \mathrm{im}(\mathrm{res}) = \dim_k H^1(G, A)$.
3. **Frobenius reciprocity and Shapiro coinduction**: evaluation isomorphism
   $(\mathrm{Coind}_S^G A)^G \simeq_k A^S$, finite-index dimension scaling
   $\dim_k \mathrm{Coind}_S^G A = [G : S] \cdot \dim_k A$ via `TauCeti.Rep.coindSubtypeEquivPi`,
   Shapiro invariance of `GaloisCohomology.localEulerPoincareChar`, equivalence of
   `GaloisCohomology.SatisfiesTateLocalDuality`, and index-scaling equivalence of
   `GaloisCohomology.SatisfiesLocalEulerPoincare`.
4. **Finite-cyclic Herbrand cancellation and Maschke vanishing**: finite-dimensionality and
   odd/even positive cohomology dimension equality for finite cyclic groups, positive cohomology
   vanishing for finite groups of order invertible in $k$ via
   `groupCohomology.subsingleton_of_isUnit_natCard`, exactness of invariants via
   `TauCeti.Rep.shortExact_map_invariantsFunctor` and of archimedean defects, and extension closure
   of `GaloisCohomology.SatisfiesGlobalEulerPoincare`.

## Main declarations

- `GaloisCohomology.finiteDimensional_X₁_of_shortExact`,
  `GaloisCohomology.finiteDimensional_X₃_of_shortExact`,
  `GaloisCohomology.finrank_rep_shortExact`,
  `GaloisCohomology.localEulerPoincareChar_shortExact_of_epi`,
  `GaloisCohomology.localEulerPoincareChar_shortExact_of_isZero_three`,
  `GaloisCohomology.satisfiesLocalEulerPoincare_shortExact_X₂`,
  `GaloisCohomology.satisfiesLocalEulerPoincare_shortExact_X₁`,
  `GaloisCohomology.satisfiesLocalEulerPoincare_shortExact_X₃`: short-exact finite-dimensionality,
  additivity, and $2$-out-of-$3$ closure for `SatisfiesLocalEulerPoincare`.
- `GaloisCohomology.finiteDimensional_groupCohomology_quotientToInvariants_one`,
  `GaloisCohomology.finrank_inf_add_finrank_range_res_eq`: degree-$1$ inflation–restriction
  finite-dimensionality and dimension formula.
- `GaloisCohomology.coindInvariantsLinearEquiv`, `GaloisCohomology.finiteDimensional_coind_iff`,
  `GaloisCohomology.finrank_coind`, `GaloisCohomology.localEulerPoincareChar_coind`,
  `GaloisCohomology.satisfiesTateLocalDuality_coind_iff`,
  `GaloisCohomology.satisfiesLocalEulerPoincare_coind_iff`: Frobenius reciprocity on invariants and
  Shapiro coinduction formulas.
- `GaloisCohomology.finiteDimensional_groupCohomology_of_finiteCyclic`,
  `GaloisCohomology.finrank_groupCohomology_odd_eq_even_of_finiteCyclic`,
  `GaloisCohomology.localEulerPoincareChar_eq_finrank_h0_of_finiteCyclic`: finite-cyclic
  Herbrand dimension cancellation.
- `GaloisCohomology.isZero_groupCohomology_succ_of_isUnit_natCard`,
  `GaloisCohomology.isZero_groupCohomology_succ_of_neZero_card`,
  `GaloisCohomology.finrank_invariants_shortExact_of_neZero_card`,
  `GaloisCohomology.signedArchimedeanDefect_shortExact_of_neZero_card`,
  `GaloisCohomology.archimedeanDefect_shortExact_of_neZero_card`,
  `GaloisCohomology.satisfiesGlobalEulerPoincare_shortExact_X₂_of_neZero_card`: Maschke coprime
  cohomology vanishing, archimedean defect additivity, and global Euler–Poincaré extension closure.
-/

@[expose] public section

namespace GaloisCohomology

/-! ### Short exact sequences and $2$-out-of-$3$ local Euler–Poincaré closure -/

section ShortExactSequences

universe u

open CategoryTheory ShortComplex groupCohomology

variable {k G : Type u} [Field k] [Group G]

/-- Along a short exact sequence $0 \to X_1 \to X_2 \to X_3 \to 0$ in `Rep k G`, if the middle
representation $X_2$ is finite-dimensional over $k$, then the subobject $X_1$ is
finite-dimensional over $k$. -/
theorem finiteDimensional_X₁_of_shortExact {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    [FiniteDimensional k X.X₂.V] :
    FiniteDimensional k X.X₁.V :=
  Module.Finite.of_injective X.f.hom.toLinearMap ((Rep.mono_iff_injective X.f).mp hX.mono_f)

/-- Along a short exact sequence $0 \to X_1 \to X_2 \to X_3 \to 0$ in `Rep k G`, if the middle
representation $X_2$ is finite-dimensional over $k$, then the quotient $X_3$ is
finite-dimensional over $k$. -/
theorem finiteDimensional_X₃_of_shortExact {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    [FiniteDimensional k X.X₂.V] :
    FiniteDimensional k X.X₃.V :=
  Module.Finite.of_surjective X.g.hom.toLinearMap ((Rep.epi_iff_surjective X.g).mp hX.epi_g)

/-- Additivity of underlying $k$-vector-space dimension along a short exact sequence
$0 \to X_1 \to X_2 \to X_3 \to 0$ in `Rep k G` when $X_2$ is finite-dimensional over $k$:
$\dim_k X_2 = \dim_k X_1 + \dim_k X_3$. -/
theorem finrank_rep_shortExact {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    [hV₂ : FiniteDimensional k X.X₂.V] :
    Module.finrank k X.X₂.V = Module.finrank k X.X₁.V + Module.finrank k X.X₃.V := by
  have : FiniteDimensional k (X.map (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))).X₂ := hV₂
  exact (hX.map_of_exact (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))).moduleCat_finrank_eq_add

/-- Nine-term long-exact-sequence additivity of `GaloisCohomology.localEulerPoincareChar`: for a
short exact sequence $0 \to X_1 \to X_2 \to X_3 \to 0$ in `Rep k G` with finite-dimensional
$H^i(G, X_1)$ ($i \in \{1, 2\}$), $H^i(G, X_2)$ ($i \in \{0, 1, 2\}$), and $H^i(G, X_3)$
($i \in \{0, 1\}$), and surjective $H^2(G, X_2) \to H^2(G, X_3)$,
$\chi(G, X_2) = \chi(G, X_1) + \chi(G, X_3)$ in $\mathbb{Z}$. -/
theorem localEulerPoincareChar_shortExact_of_epi {X : ShortComplex (Rep.{u} k G)}
    (hX : X.ShortExact)
    [FiniteDimensional k (groupCohomology X.X₁ 1)]
    [FiniteDimensional k (groupCohomology X.X₁ 2)]
    [FiniteDimensional k (groupCohomology X.X₂ 0)]
    [FiniteDimensional k (groupCohomology X.X₂ 1)]
    [FiniteDimensional k (groupCohomology X.X₂ 2)]
    [FiniteDimensional k (groupCohomology X.X₃ 0)]
    [FiniteDimensional k (groupCohomology X.X₃ 1)]
    [Epi (map (.id G) X.g 2)] :
    localEulerPoincareChar X.X₂ =
      localEulerPoincareChar X.X₁ + localEulerPoincareChar X.X₃ := by
  have : Mono X.f := hX.mono_f
  have : Mono (map (.id G) X.f 0) :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 (by simp)
  have e0' : Module.finrank k (LinearMap.range (map (.id G) X.f 0).hom) =
      Module.finrank k (groupCohomology X.X₁ 0) :=
    LinearMap.finrank_range_of_inj
      ((ModuleCat.mono_iff_injective (map (.id G) X.f 0)).mp inferInstance)
  have e0 : Module.finrank k (groupCohomology X.X₂ 0) =
      Module.finrank k (LinearMap.range (map (.id G) X.f 0).hom) +
        Module.finrank k (LinearMap.range (map (.id G) X.g 0).hom) :=
    LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp (mapShortComplex₂_exact hX 0))
  have e0'' : Module.finrank k (groupCohomology X.X₃ 0) =
      Module.finrank k (LinearMap.range (map (.id G) X.g 0).hom) +
        Module.finrank k (LinearMap.range (δ hX 0 1 rfl).hom) :=
    LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp
        (mapShortComplex₃_exact hX (i := 0) (j := 1) rfl))
  have e1' : Module.finrank k (groupCohomology X.X₁ 1) =
      Module.finrank k (LinearMap.range (δ hX 0 1 rfl).hom) +
        Module.finrank k (LinearMap.range (map (.id G) X.f 1).hom) :=
    LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp
        (mapShortComplex₁_exact hX (i := 0) (j := 1) rfl))
  have e1 : Module.finrank k (groupCohomology X.X₂ 1) =
      Module.finrank k (LinearMap.range (map (.id G) X.f 1).hom) +
        Module.finrank k (LinearMap.range (map (.id G) X.g 1).hom) :=
    LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp (mapShortComplex₂_exact hX 1))
  have e1'' : Module.finrank k (groupCohomology X.X₃ 1) =
      Module.finrank k (LinearMap.range (map (.id G) X.g 1).hom) +
        Module.finrank k (LinearMap.range (δ hX 1 2 rfl).hom) :=
    LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp
        (mapShortComplex₃_exact hX (i := 1) (j := 2) rfl))
  have e2' : Module.finrank k (groupCohomology X.X₁ 2) =
      Module.finrank k (LinearMap.range (δ hX 1 2 rfl).hom) +
        Module.finrank k (LinearMap.range (map (.id G) X.f 2).hom) :=
    LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp
        (mapShortComplex₁_exact hX (i := 1) (j := 2) rfl))
  have e2 : Module.finrank k (groupCohomology X.X₂ 2) =
      Module.finrank k (LinearMap.range (map (.id G) X.f 2).hom) +
        Module.finrank k (LinearMap.range (map (.id G) X.g 2).hom) :=
    LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp (mapShortComplex₂_exact hX 2))
  have e2'' : Module.finrank k (LinearMap.range (map (.id G) X.g 2).hom) =
      Module.finrank k (groupCohomology X.X₃ 2) := by
    rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance), finrank_top]
  simp only [localEulerPoincareChar_apply]
  linarith

/-- If $H^3(G, X_1)$ is a zero object, then the degree-$2$ map $H^2(G, X_2) \to H^2(G, X_3)$
induced by a short exact sequence $0 \to X_1 \to X_2 \to X_3 \to 0$ is an epimorphism. -/
theorem epi_map_two_of_isZero_three {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    (hH3 : Limits.IsZero (groupCohomology X.X₁ 3)) :
    Epi (map (.id G) X.g 2) :=
  (mapShortComplex₃_exact hX (i := 2) (j := 3) rfl).epi_f_iff.mpr (hH3.eq_of_tgt _ _)

/-- Additivity of `GaloisCohomology.localEulerPoincareChar` along a short exact sequence
$0 \to X_1 \to X_2 \to X_3 \to 0$ in `Rep k G` when $H^3(G, X_1)$ is a zero object. -/
theorem localEulerPoincareChar_shortExact_of_isZero_three {X : ShortComplex (Rep.{u} k G)}
    (hX : X.ShortExact)
    [FiniteDimensional k (groupCohomology X.X₁ 1)]
    [FiniteDimensional k (groupCohomology X.X₁ 2)]
    [FiniteDimensional k (groupCohomology X.X₂ 0)]
    [FiniteDimensional k (groupCohomology X.X₂ 1)]
    [FiniteDimensional k (groupCohomology X.X₂ 2)]
    [FiniteDimensional k (groupCohomology X.X₃ 0)]
    [FiniteDimensional k (groupCohomology X.X₃ 1)]
    (hH3 : Limits.IsZero (groupCohomology X.X₁ 3)) :
    localEulerPoincareChar X.X₂ =
      localEulerPoincareChar X.X₁ + localEulerPoincareChar X.X₃ := by
  have : Epi (map (.id G) X.g 2) := epi_map_two_of_isZero_three hX hH3
  exact localEulerPoincareChar_shortExact_of_epi hX

/-- Extension closure ($2$-out-of-$3$, middle term) of
`GaloisCohomology.SatisfiesLocalEulerPoincare` along a short exact sequence
$0 \to X_1 \to X_2 \to X_3 \to 0$ with surjective
$H^2(G, X_2) \to H^2(G, X_3)$: if $X_1$ and $X_3$ satisfy the local Euler–Poincaré formula at
$d_v \in \mathbb{N}$, then $X_2$ and $H^i(G, X_2)$ ($i \in \{0, 1, 2\}$) are automatically
finite-dimensional and $X_2$ satisfies the local Euler–Poincaré formula at $d_v$. -/
theorem satisfiesLocalEulerPoincare_shortExact_X₂ {X : ShortComplex (Rep.{u} k G)}
    (hX : X.ShortExact) (localDegree : ℕ)
    [Epi (map (.id G) X.g 2)]
    [h1 : SatisfiesLocalEulerPoincare X.X₁ localDegree]
    [h3 : SatisfiesLocalEulerPoincare X.X₃ localDegree] :
    SatisfiesLocalEulerPoincare X.X₂ localDegree := by
  have : FiniteDimensional k (X.map (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))).X₁ :=
    h1.finiteDimensional_V
  have : FiniteDimensional k (X.map (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))).X₃ :=
    h3.finiteDimensional_V
  have hV₂ : FiniteDimensional k X.X₂.V :=
    TauCeti.finiteDimensional_of_exact
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp
        (hX.exact.map (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))))
  have : FiniteDimensional k (groupCohomology X.X₁ 0) := h1.finiteDimensional_h0
  have : FiniteDimensional k (groupCohomology X.X₃ 0) := h3.finiteDimensional_h0
  have : FiniteDimensional k (groupCohomology X.X₂ 0) :=
    TauCeti.finiteDimensional_of_exact (f := (map (.id G) X.f 0).hom) (g := (map (.id G) X.g 0).hom)
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp (mapShortComplex₂_exact hX 0))
  have : FiniteDimensional k (groupCohomology X.X₁ 1) := h1.finiteDimensional_h1
  have : FiniteDimensional k (groupCohomology X.X₃ 1) := h3.finiteDimensional_h1
  have hH1₂ : FiniteDimensional k (groupCohomology X.X₂ 1) :=
    TauCeti.finiteDimensional_of_exact (f := (map (.id G) X.f 1).hom) (g := (map (.id G) X.g 1).hom)
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp (mapShortComplex₂_exact hX 1))
  have : FiniteDimensional k (groupCohomology X.X₁ 2) := h1.finiteDimensional_h2
  have : FiniteDimensional k (groupCohomology X.X₃ 2) := h3.finiteDimensional_h2
  have hH2₂ : FiniteDimensional k (groupCohomology X.X₂ 2) :=
    TauCeti.finiteDimensional_of_exact (f := (map (.id G) X.f 2).hom) (g := (map (.id G) X.g 2).hom)
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp (mapShortComplex₂_exact hX 2))
  rw [satisfiesLocalEulerPoincare_iff_localEulerPoincareChar]
  refine ⟨hV₂, hH1₂, hH2₂, ?_⟩
  rw [localEulerPoincareChar_shortExact_of_epi hX, finrank_rep_shortExact hX,
    ((satisfiesLocalEulerPoincare_iff_localEulerPoincareChar X.X₁ localDegree).mp h1).2.2.2,
    ((satisfiesLocalEulerPoincare_iff_localEulerPoincareChar X.X₃ localDegree).mp h3).2.2.2,
    Nat.cast_add]
  ring

/-- Subobject closure ($2$-out-of-$3$, left term) of `GaloisCohomology.SatisfiesLocalEulerPoincare`
along a short exact sequence $0 \to X_1 \to X_2 \to X_3 \to 0$ with surjective
$H^2(G, X_2) \to H^2(G, X_3)$: if $X_2$ and $X_3$ satisfy the local Euler–Poincaré formula at
$d_v \in \mathbb{N}$, then $X_1$ and $H^i(G, X_1)$ ($i \in \{0, 1, 2\}$) are automatically
finite-dimensional and $X_1$ satisfies the local Euler–Poincaré formula at $d_v$. -/
theorem satisfiesLocalEulerPoincare_shortExact_X₁ {X : ShortComplex (Rep.{u} k G)}
    (hX : X.ShortExact) (localDegree : ℕ)
    [Epi (map (.id G) X.g 2)]
    [h2 : SatisfiesLocalEulerPoincare X.X₂ localDegree]
    [h3 : SatisfiesLocalEulerPoincare X.X₃ localDegree] :
    SatisfiesLocalEulerPoincare X.X₁ localDegree := by
  have : FiniteDimensional k X.X₂.V := h2.finiteDimensional_V
  have hV₁ : FiniteDimensional k X.X₁.V := finiteDimensional_X₁_of_shortExact hX
  have : FiniteDimensional k (groupCohomology X.X₂ 0) := h2.finiteDimensional_h0
  have : FiniteDimensional k (groupCohomology X.X₃ 0) := h3.finiteDimensional_h0
  have : FiniteDimensional k (groupCohomology X.X₂ 1) := h2.finiteDimensional_h1
  have : FiniteDimensional k (groupCohomology X.X₃ 1) := h3.finiteDimensional_h1
  have : FiniteDimensional k (groupCohomology X.X₂ 2) := h2.finiteDimensional_h2
  have hH1₁ : FiniteDimensional k (groupCohomology X.X₁ 1) :=
    TauCeti.finiteDimensional_of_exact (f := (δ hX 0 1 rfl).hom) (g := (map (.id G) X.f 1).hom)
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp
        (mapShortComplex₁_exact hX (i := 0) (j := 1) rfl))
  have hH2₁ : FiniteDimensional k (groupCohomology X.X₁ 2) :=
    TauCeti.finiteDimensional_of_exact (f := (δ hX 1 2 rfl).hom) (g := (map (.id G) X.f 2).hom)
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp
        (mapShortComplex₁_exact hX (i := 1) (j := 2) rfl))
  rw [satisfiesLocalEulerPoincare_iff_localEulerPoincareChar]
  refine ⟨hV₁, hH1₁, hH2₁, ?_⟩
  have hχ := localEulerPoincareChar_shortExact_of_epi hX
  have hd := finrank_rep_shortExact hX
  have hEP₂ :=
    ((satisfiesLocalEulerPoincare_iff_localEulerPoincareChar X.X₂ localDegree).mp h2).2.2.2
  have hEP₃ :=
    ((satisfiesLocalEulerPoincare_iff_localEulerPoincareChar X.X₃ localDegree).mp h3).2.2.2
  rw [hd, Nat.cast_add] at hEP₂
  linarith

/-- Quotient closure ($2$-out-of-$3$, right term) of `GaloisCohomology.SatisfiesLocalEulerPoincare`
along a short exact sequence $0 \to X_1 \to X_2 \to X_3 \to 0$ with surjective
$H^2(G, X_2) \to H^2(G, X_3)$: if $X_1$ and $X_2$ satisfy the local Euler–Poincaré formula at
$d_v \in \mathbb{N}$, then $X_3$ and $H^i(G, X_3)$ ($i \in \{0, 1, 2\}$) are automatically
finite-dimensional and $X_3$ satisfies the local Euler–Poincaré formula at $d_v$. -/
theorem satisfiesLocalEulerPoincare_shortExact_X₃ {X : ShortComplex (Rep.{u} k G)}
    (hX : X.ShortExact) (localDegree : ℕ)
    [Epi (map (.id G) X.g 2)]
    [h1 : SatisfiesLocalEulerPoincare X.X₁ localDegree]
    [h2 : SatisfiesLocalEulerPoincare X.X₂ localDegree] :
    SatisfiesLocalEulerPoincare X.X₃ localDegree := by
  have : FiniteDimensional k X.X₂.V := h2.finiteDimensional_V
  have hV₃ : FiniteDimensional k X.X₃.V := finiteDimensional_X₃_of_shortExact hX
  have : FiniteDimensional k (groupCohomology X.X₃ 0) :=
    finiteDimensional_groupCohomology_zero_of_finiteDimensional X.X₃
  have : FiniteDimensional k (groupCohomology X.X₂ 0) := h2.finiteDimensional_h0
  have : FiniteDimensional k (groupCohomology X.X₁ 1) := h1.finiteDimensional_h1
  have : FiniteDimensional k (groupCohomology X.X₂ 1) := h2.finiteDimensional_h1
  have : FiniteDimensional k (groupCohomology X.X₁ 2) := h1.finiteDimensional_h2
  have : FiniteDimensional k (groupCohomology X.X₂ 2) := h2.finiteDimensional_h2
  have hH1₃ : FiniteDimensional k (groupCohomology X.X₃ 1) :=
    TauCeti.finiteDimensional_of_exact (f := (map (.id G) X.g 1).hom) (g := (δ hX 1 2 rfl).hom)
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp
        (mapShortComplex₃_exact hX (i := 1) (j := 2) rfl))
  have hH2₃ : FiniteDimensional k (groupCohomology X.X₃ 2) :=
    Module.Finite.of_surjective (map (.id G) X.g 2).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  rw [satisfiesLocalEulerPoincare_iff_localEulerPoincareChar]
  refine ⟨hV₃, hH1₃, hH2₃, ?_⟩
  have hχ := localEulerPoincareChar_shortExact_of_epi hX
  have hd := finrank_rep_shortExact hX
  have hEP₁ :=
    ((satisfiesLocalEulerPoincare_iff_localEulerPoincareChar X.X₁ localDegree).mp h1).2.2.2
  have hEP₂ :=
    ((satisfiesLocalEulerPoincare_iff_localEulerPoincareChar X.X₂ localDegree).mp h2).2.2.2
  rw [hd, Nat.cast_add] at hEP₂
  linarith

end ShortExactSequences

/-! ### Degree-$1$ inflation–restriction dimension identity -/

section InflationRestriction

universe u

open CategoryTheory groupCohomology

variable {k G : Type u} [Field k] [Group G] (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
  [hH1 : FiniteDimensional k (groupCohomology A 1)]

/-- Injectivity of inflation $H^1(G / S, A^S) \hookrightarrow H^1(G, A)$ transfers
finite-dimensionality from $H^1(G, A)$ to $H^1(G / S, A^S)$. -/
theorem finiteDimensional_groupCohomology_quotientToInvariants_one :
    FiniteDimensional k (groupCohomology (A.quotientToInvariants S) 1) := by
  have : FiniteDimensional k (H1InfRes A S).X₂ := hH1
  exact Module.Finite.of_injective (H1InfRes A S).f.hom
    ((ModuleCat.mono_iff_injective (H1InfRes A S).f).mp inferInstance)

/-- Inflation–restriction exact-sequence dimension identity in degree $1$: for any normal subgroup
$S \trianglelefteq G$ and representation $A : \mathrm{Rep}\,k\,G$ with finite-dimensional
$H^1(G, A)$,
$\dim_k H^1(G / S, A^S) + \dim_k \mathrm{im}(\mathrm{res} : H^1(G, A) \to H^1(S, A)) =
\dim_k H^1(G, A)$. -/
theorem finrank_inf_add_finrank_range_res_eq :
    Module.finrank k (groupCohomology (A.quotientToInvariants S) 1) +
      Module.finrank k (LinearMap.range (H1InfRes A S).g.hom) =
      Module.finrank k (groupCohomology A 1) := by
  have : FiniteDimensional k (H1InfRes A S).X₁ :=
    finiteDimensional_groupCohomology_quotientToInvariants_one A S
  have : FiniteDimensional k (H1InfRes A S).X₂ := hH1
  have hr := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (H1InfRes_exact A S))
  rw [LinearMap.finrank_range_of_inj
    ((ModuleCat.mono_iff_injective (H1InfRes A S).f).mp inferInstance)] at hr
  exact hr.symm

end InflationRestriction

/-! ### Frobenius reciprocity on invariants and Shapiro coinduction -/

section CoinducedInvariants

universe u v w

variable {k : Type u} {G : Type v} [CommRing k] [Group G] {S : Subgroup G} (A : Rep.{w} k S)

/-- Frobenius reciprocity on invariants: canonical $k$-linear isomorphism
$(\mathrm{Coind}_S^G A)^G \simeq_k A^S$ given by evaluation at $1 \in G$, with inverse sending
$a \in A^S$ to the constant function $g \mapsto a$. -/
def coindInvariantsLinearEquiv :
    (Rep.coind S.subtype A).ρ.invariants ≃ₗ[k] A.ρ.invariants where
  toFun f := ⟨f.1.1 1, fun s ↦ by
    have heq : f.1.1 (s.1 * 1) = A.ρ s (f.1.1 1) := f.1.2 s 1
    have hinv : f.1.1 (1 * s.1) = f.1.1 1 := congrFun (Subtype.ext_iff.mp (f.2 s.1)) 1
    rw [mul_one] at heq
    rw [one_mul] at hinv
    exact heq.symm.trans hinv⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨⟨fun _ ↦ a.1, fun s _ ↦ (a.2 s).symm⟩, fun _ ↦ rfl⟩
  left_inv f := Subtype.ext <| Subtype.ext <| funext fun g ↦ by
    have h : f.1.1 (1 * g) = f.1.1 1 := congrFun (Subtype.ext_iff.mp (f.2 g)) 1
    rw [one_mul] at h
    exact h.symm
  right_inv _ := rfl

/-- Definitional unfolding of `GaloisCohomology.coindInvariantsLinearEquiv`. -/
lemma coindInvariantsLinearEquiv_def :
    coindInvariantsLinearEquiv A =
      { toFun := fun f ↦ ⟨f.1.1 1, fun s ↦ by
          have heq : f.1.1 (s.1 * 1) = A.ρ s (f.1.1 1) := f.1.2 s 1
          have hinv : f.1.1 (1 * s.1) = f.1.1 1 := congrFun (Subtype.ext_iff.mp (f.2 s.1)) 1
          rw [mul_one] at heq
          rw [one_mul] at hinv
          exact heq.symm.trans hinv⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun a ↦ ⟨⟨fun _ ↦ a.1, fun s _ ↦ (a.2 s).symm⟩, fun _ ↦ rfl⟩
        left_inv := fun f ↦ Subtype.ext <| Subtype.ext <| funext fun g ↦ by
          have h : f.1.1 (1 * g) = f.1.1 1 := congrFun (Subtype.ext_iff.mp (f.2 g)) 1
          rw [one_mul] at h
          exact h.symm
        right_inv := fun _ ↦ rfl } := rfl

/-- Forward evaluation of `GaloisCohomology.coindInvariantsLinearEquiv`: evaluates at `1 : G`. -/
@[simp, grind =]
lemma coindInvariantsLinearEquiv_apply (f : (Rep.coind S.subtype A).ρ.invariants) :
    (coindInvariantsLinearEquiv A f).1 = f.1.1 1 := rfl

/-- Inverse evaluation of `GaloisCohomology.coindInvariantsLinearEquiv`: constant map on `G`. -/
@[simp, grind =]
lemma coindInvariantsLinearEquiv_symm_apply (a : A.ρ.invariants) (g : G) :
    ((coindInvariantsLinearEquiv A).symm a).1.1 g = a.1 := rfl

end CoinducedInvariants

section CoinducedDimension

universe u v w

variable {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} (A : Rep.{w} k S)

/-- The invariant submodule $(\mathrm{Coind}_S^G A)^G$ is finite-dimensional over $k$ if and only
if $A^S$ is finite-dimensional over $k$. -/
theorem finiteDimensional_invariants_coind_iff :
    FiniteDimensional k (Rep.coind S.subtype A).ρ.invariants ↔
      FiniteDimensional k A.ρ.invariants :=
  Module.Finite.equiv_iff (coindInvariantsLinearEquiv A)

/-- Dimension equality $\dim_k (\mathrm{Coind}_S^G A)^G = \dim_k A^S$ across Frobenius reciprocity
on invariants. -/
theorem finrank_invariants_coind :
    Module.finrank k (Rep.coind S.subtype A).ρ.invariants = Module.finrank k A.ρ.invariants :=
  (coindInvariantsLinearEquiv A).finrank_eq

/-- For a finite-index subgroup $S \le G$, the coinduced representation $\mathrm{Coind}_S^G A$ is
finite-dimensional over $k$ if and only if $A$ is finite-dimensional over $k$. -/
theorem finiteDimensional_coind_iff [S.FiniteIndex] :
    FiniteDimensional k (Rep.coind S.subtype A).V ↔ FiniteDimensional k A.V := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : FiniteDimensional k (Quotient (QuotientGroup.rightRel S) → A) :=
      (TauCeti.Rep.coindSubtypeEquivPi A).finiteDimensional
    let q : Quotient (QuotientGroup.rightRel S) := Quotient.mk'' 1
    exact Module.Finite.of_surjective
      (LinearMap.proj (R := k) (φ := fun _ ↦ A) q) (LinearMap.proj_surjective q)
  · classical
    have : Fintype (G ⧸ S) := S.fintypeQuotientOfFiniteIndex
    have : Fintype (Quotient (QuotientGroup.rightRel S)) :=
      QuotientGroup.fintypeQuotientRightRel
    exact (TauCeti.Rep.coindSubtypeEquivPi A).symm.finiteDimensional

/-- For any finite-index subgroup $S \le G$ and $S$-representation $A$,
$\dim_k \mathrm{Coind}_S^G A = [G : S] \cdot \dim_k A$ (with both sides equal to $0$ when $A$ is
infinite-dimensional over $k$). -/
theorem finrank_coind [S.FiniteIndex] :
    Module.finrank k (Rep.coind S.subtype A).V = S.index * Module.finrank k A.V := by
  by_cases hA : FiniteDimensional k A.V
  · classical
    have : Fintype (G ⧸ S) := S.fintypeQuotientOfFiniteIndex
    have : Fintype (Quotient (QuotientGroup.rightRel S)) :=
      QuotientGroup.fintypeQuotientRightRel
    rw [(TauCeti.Rep.coindSubtypeEquivPi A).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S),
      ← Subgroup.index_eq_card]
  · have hcoind : ¬ FiniteDimensional k (Rep.coind S.subtype A).V :=
      mt (finiteDimensional_coind_iff A).mp hA
    rw [Module.finrank_of_not_finite hcoind, Module.finrank_of_not_finite hA, mul_zero]

end CoinducedDimension

section ShapiroCohomology

universe u

open CategoryTheory groupCohomology

variable {k G : Type u} [Field k] [Group G]

/-- By Shapiro's lemma, $H^n(G, \mathrm{Coind}_S^G A)$ is finite-dimensional over $k$ if and only
if $H^n(S, A)$ is finite-dimensional over $k$. -/
theorem finiteDimensional_groupCohomology_coind_iff {S : Subgroup G} (A : Rep.{u} k S) (n : ℕ) :
    FiniteDimensional k (groupCohomology (Rep.coind S.subtype A) n) ↔
      FiniteDimensional k (groupCohomology A n) :=
  Module.Finite.equiv_iff (coindIso A n).toLinearEquiv

/-- Shapiro's lemma invariance of `GaloisCohomology.localEulerPoincareChar`:
$\chi(G, \mathrm{Coind}_S^G A) = \chi(S, A)$ for any subgroup $S \le G$ and representation
$A : \mathrm{Rep}\,k\,S$. -/
theorem localEulerPoincareChar_coind {S : Subgroup G} (A : Rep.{u} k S) :
    localEulerPoincareChar (Rep.coind S.subtype A) = localEulerPoincareChar A := by
  simp only [localEulerPoincareChar_apply,
    (coindIso A 0).toLinearEquiv.finrank_eq,
    (coindIso A 1).toLinearEquiv.finrank_eq,
    (coindIso A 2).toLinearEquiv.finrank_eq]

/-- Shapiro's lemma equivalence for `GaloisCohomology.SatisfiesTateLocalDuality`: for any subgroup
$S \le G$ and $S$-representations $A, A_{\mathrm{dual}}$, the coinduced pair
$(\mathrm{Coind}_S^G A, \mathrm{Coind}_S^G A_{\mathrm{dual}})$ satisfies Tate local duality for $G$
if and only if $(A, A_{\mathrm{dual}})$ satisfies Tate local duality for $S$. -/
theorem satisfiesTateLocalDuality_coind_iff {S : Subgroup G} (A dualTwist : Rep.{u} k S) :
    SatisfiesTateLocalDuality (Rep.coind S.subtype A) (Rep.coind S.subtype dualTwist) ↔
      SatisfiesTateLocalDuality A dualTwist := by
  rw [satisfiesTateLocalDuality_iff, satisfiesTateLocalDuality_iff,
    finiteDimensional_groupCohomology_coind_iff,
    finiteDimensional_groupCohomology_coind_iff,
    (coindIso A 2).toLinearEquiv.finrank_eq,
    (coindIso dualTwist 0).toLinearEquiv.finrank_eq]

/-- Forward implication of `satisfiesTateLocalDuality_coind_iff`: coinduction preserves
`GaloisCohomology.SatisfiesTateLocalDuality`. -/
theorem satisfiesTateLocalDuality_coind_coind {S : Subgroup G} (A dualTwist : Rep.{u} k S)
    [SatisfiesTateLocalDuality A dualTwist] :
    SatisfiesTateLocalDuality (Rep.coind S.subtype A) (Rep.coind S.subtype dualTwist) :=
  (satisfiesTateLocalDuality_coind_iff A dualTwist).mpr inferInstance

/-- Shapiro degree-scaling equivalence for `GaloisCohomology.SatisfiesLocalEulerPoincare`: for any
finite-index subgroup $S \le G$, representation $A : \mathrm{Rep}\,k\,S$, and $d_v \in \mathbb{N}$,
$\mathrm{Coind}_S^G A$ satisfies the local Euler–Poincaré formula for $G$ at local degree $d_v$ if
and only if $A$ satisfies the local Euler–Poincaré formula for $S$ at scaled local degree
$[G : S] \cdot d_v$. -/
theorem satisfiesLocalEulerPoincare_coind_iff {S : Subgroup G} [S.FiniteIndex]
    (A : Rep.{u} k S) (localDegree : ℕ) :
    SatisfiesLocalEulerPoincare (Rep.coind S.subtype A) localDegree ↔
      SatisfiesLocalEulerPoincare A (S.index * localDegree) := by
  rw [satisfiesLocalEulerPoincare_iff_localEulerPoincareChar,
    satisfiesLocalEulerPoincare_iff_localEulerPoincareChar,
    finiteDimensional_coind_iff,
    finiteDimensional_groupCohomology_coind_iff,
    finiteDimensional_groupCohomology_coind_iff,
    localEulerPoincareChar_coind, finrank_coind]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  push_cast
  constructor <;> intro h <;> linarith

end ShapiroCohomology

/-! ### Finite-cyclic Herbrand cancellation -/

section FiniteCyclicHerbrand

universe u

open CategoryTheory ShortComplex groupCohomology

variable {k G : Type u} [Field k] [CommGroup G] [Finite G] (A : Rep.{u} k G)
  [FiniteDimensional k A.V]

/-- For any finite-dimensional $k$-representation $A$ of a finite cyclic group $G = \langle g
\rangle$, the group cohomology space $H^n(G, A)$ is finite-dimensional over $k$ in every degree
$n \in \mathbb{N}$. -/
theorem finiteDimensional_groupCohomology_of_finiteCyclic
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ) :
    FiniteDimensional k (groupCohomology A n) := by
  have : Fintype G := Fintype.ofFinite G
  rcases eq_or_ne n 0 with rfl | hn0
  · exact (Rep.FiniteCyclicGroup.groupCohomologyIso₀ A g hg).symm.toLinearEquiv.finiteDimensional
  · rcases Nat.even_or_odd n with hn | hn
    · have : NeZero n := ⟨hn0⟩
      have : FiniteDimensional k (Rep.FiniteCyclicGroup.normHomCompSub A g).X₂ := ‹_›
      have : FiniteDimensional k (Rep.FiniteCyclicGroup.normHomCompSub A g).homology :=
        ShortComplex.finite_homology _
      exact (Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg n
        hn).symm.toLinearEquiv.finiteDimensional
    · have : FiniteDimensional k (Rep.FiniteCyclicGroup.subCompNormHom A g).X₂ := ‹_›
      have : FiniteDimensional k (Rep.FiniteCyclicGroup.subCompNormHom A g).homology :=
        ShortComplex.finite_homology _
      exact (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg n
        hn).symm.toLinearEquiv.finiteDimensional

/-- Herbrand dimension equality for finite-dimensional $k$-representations of a finite cyclic group
$G = \langle g \rangle$: $\dim_k H^i(G, A) = \dim_k H^j(G, A)$ for every odd degree $i \in
\mathbb{N}$ and every positive even degree $j \in \mathbb{N}$. -/
theorem finrank_groupCohomology_odd_eq_even_of_finiteCyclic
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    {i j : ℕ} (hi : Odd i) [NeZero j] (hj : Even j) :
    Module.finrank k (groupCohomology A i) = Module.finrank k (groupCohomology A j) := by
  have : Fintype G := Fintype.ofFinite G
  rw [(Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg i hi).toLinearEquiv.finrank_eq,
    (Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg j hj).toLinearEquiv.finrank_eq]
  have h1 : Module.finrank k (Rep.FiniteCyclicGroup.subCompNormHom A g).homology +
      Module.finrank k (LinearMap.range (Rep.FiniteCyclicGroup.normHomCompSub A g).g.hom) =
      Module.finrank k (LinearMap.ker (Rep.FiniteCyclicGroup.normHomCompSub A g).f.hom) :=
    ShortComplex.finrank_homology_add_finrank_range_f (Rep.FiniteCyclicGroup.subCompNormHom A g)
  have hk1 : Module.finrank k (LinearMap.range (Rep.FiniteCyclicGroup.normHomCompSub A g).f.hom) +
      Module.finrank k (LinearMap.ker (Rep.FiniteCyclicGroup.normHomCompSub A g).f.hom) =
      Module.finrank k A.V :=
    LinearMap.finrank_range_add_finrank_ker (Rep.FiniteCyclicGroup.normHomCompSub A g).f.hom
  have h2 := ShortComplex.finrank_homology_add_finrank_range_f
    (Rep.FiniteCyclicGroup.normHomCompSub A g)
  have hk2 : Module.finrank k (LinearMap.range (Rep.FiniteCyclicGroup.normHomCompSub A g).g.hom) +
      Module.finrank k (LinearMap.ker (Rep.FiniteCyclicGroup.normHomCompSub A g).g.hom) =
      Module.finrank k A.V :=
    LinearMap.finrank_range_add_finrank_ker (Rep.FiniteCyclicGroup.normHomCompSub A g).g.hom
  omega

/-- For any finite-dimensional $k$-representation $A$ of a finite cyclic group $G = \langle g
\rangle$, cancellation of $\dim_k H^1(G, A)$ and $\dim_k H^2(G, A)$ reduces
`GaloisCohomology.localEulerPoincareChar` to $\dim_k H^0(G, A)$. -/
theorem localEulerPoincareChar_eq_finrank_h0_of_finiteCyclic
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    localEulerPoincareChar A = (Module.finrank k (groupCohomology A 0) : ℤ) := by
  rw [localEulerPoincareChar_apply,
    finrank_groupCohomology_odd_eq_even_of_finiteCyclic A g hg (i := 1) (j := 2)
      (by decide) (by decide)]
  ring

/-- Invariant-subspace form of `localEulerPoincareChar_eq_finrank_h0_of_finiteCyclic` for finite
cyclic groups: $\chi(G, A) = \dim_k A^G$ in $\mathbb{Z}$. -/
theorem localEulerPoincareChar_eq_finrank_invariants_of_finiteCyclic
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    localEulerPoincareChar A = (Module.finrank k A.ρ.invariants : ℤ) := by
  rw [localEulerPoincareChar_eq_finrank_h0_of_finiteCyclic A g hg,
    finrank_groupCohomology_zero_eq_finrank_invariants]

end FiniteCyclicHerbrand

/-! ### Maschke coprime-order vanishing and global extension closure -/

section MaschkeVanishing

universe u

open CategoryTheory ShortComplex groupCohomology

/-- Coprime-order positive group cohomology vanishing: if $G$ is finite and $|G|$ is a unit in the
commutative ring $k$, then $H^{n+1}(G, A)$ is a zero object for every representation
$A : \mathrm{Rep}\,k\,G$ and every $n \in \mathbb{N}$. -/
theorem isZero_groupCohomology_succ_of_isUnit_natCard {k G : Type u} [CommRing k] [Group G]
    [Finite G] (A : Rep.{u} k G) (h : IsUnit (Nat.card G : k)) (n : ℕ) :
    Limits.IsZero (groupCohomology A (n + 1)) := by
  have := groupCohomology.subsingleton_of_isUnit_natCard A h n
  exact ModuleCat.isZero_of_subsingleton _

/-- Maschke coprime-order cohomology vanishing over a field: if $G$ is finite and $|G| \ne 0$ in
$k$, then $H^{n+1}(G, A)$ is a zero object for every representation $A : \mathrm{Rep}\,k\,G$ and
every $n \in \mathbb{N}$. -/
theorem isZero_groupCohomology_succ_of_neZero_card {k G : Type u} [Field k] [Group G]
    [Finite G] [NeZero (Nat.card G : k)] (A : Rep.{u} k G) (n : ℕ) :
    Limits.IsZero (groupCohomology A (n + 1)) :=
  isZero_groupCohomology_succ_of_isUnit_natCard A (NeZero.ne (Nat.card G : k)).isUnit n

private lemma finiteDimensional_groupCohomology_succ_of_neZero_card {k G : Type u} [Field k]
    [Group G] [Finite G] [NeZero (Nat.card G : k)] (A : Rep.{u} k G) (n : ℕ) :
    FiniteDimensional k (groupCohomology A (n + 1)) := by
  have := groupCohomology.subsingleton_of_isUnit_natCard A (NeZero.ne (Nat.card G : k)).isUnit n
  exact Module.Finite.of_finite

/-- Dimension form of Maschke cohomology vanishing: when $G$ is finite and $|G| \ne 0$ in $k$,
$\dim_k H^{n+1}(G, A) = 0$ for every representation $A : \mathrm{Rep}\,k\,G$ and $n \in
\mathbb{N}$. -/
theorem finrank_groupCohomology_succ_eq_zero_of_neZero_card {k G : Type u} [Field k] [Group G]
    [Finite G] [NeZero (Nat.card G : k)] (A : Rep.{u} k G) (n : ℕ) :
    Module.finrank k (groupCohomology A (n + 1)) = 0 := by
  have := groupCohomology.subsingleton_of_isUnit_natCard A (NeZero.ne (Nat.card G : k)).isUnit n
  exact Module.finrank_zero_of_subsingleton

/-- Under Maschke's hypothesis ($G$ finite with $|G| \ne 0$ in $k$),
$\chi(G, A) = \dim_k A^G$ in $\mathbb{Z}$ for every representation $A : \mathrm{Rep}\,k\,G$. -/
theorem localEulerPoincareChar_eq_finrank_invariants_of_neZero_card {k G : Type u} [Field k]
    [Group G] [Finite G] [NeZero (Nat.card G : k)] (A : Rep.{u} k G) :
    localEulerPoincareChar A = (Module.finrank k A.ρ.invariants : ℤ) := by
  rw [localEulerPoincareChar_apply, finrank_groupCohomology_zero_eq_finrank_invariants,
    finrank_groupCohomology_succ_eq_zero_of_neZero_card A 0,
    finrank_groupCohomology_succ_eq_zero_of_neZero_card A 1]
  ring

/-- Under Maschke's hypothesis ($G$ finite with $|G| \ne 0$ in $k$), any representation $A$ paired
with a dual representation $A_{\mathrm{dual}}$ having trivial invariants $(A_{\mathrm{dual}})^G = 0$
satisfies `GaloisCohomology.SatisfiesTateLocalDuality`. -/
theorem satisfiesTateLocalDuality_of_neZero_card {k G : Type u} [Field k] [Group G]
    [Finite G] [NeZero (Nat.card G : k)] (A dualTwist : Rep.{u} k G)
    (h0Dual : dualTwist.ρ.invariants = ⊥) :
    SatisfiesTateLocalDuality A dualTwist := by
  rw [satisfiesTateLocalDuality_iff_invariants]
  refine ⟨finiteDimensional_groupCohomology_succ_of_neZero_card A 1, ?_, ?_⟩
  · rw [h0Dual]
    infer_instance
  · rw [finrank_groupCohomology_succ_eq_zero_of_neZero_card A 1, h0Dual, finrank_bot]

/-- Under Maschke's hypothesis ($G$ finite with $|G| \ne 0$ in $k$), any finite-dimensional
representation $A$ with trivial invariants $A^G = 0$ satisfies
`GaloisCohomology.SatisfiesLocalEulerPoincare A 0`. -/
theorem satisfiesLocalEulerPoincare_zero_of_neZero_card {k G : Type u} [Field k] [Group G]
    [Finite G] [NeZero (Nat.card G : k)] (A : Rep.{u} k G) [FiniteDimensional k A.V]
    (h0 : A.ρ.invariants = ⊥) :
    SatisfiesLocalEulerPoincare A 0 := by
  have : FiniteDimensional k (groupCohomology A 1) :=
    finiteDimensional_groupCohomology_succ_of_neZero_card A 0
  have : FiniteDimensional k (groupCohomology A 2) :=
    finiteDimensional_groupCohomology_succ_of_neZero_card A 1
  refine SatisfiesLocalEulerPoincare.of_eq ?_
  rw [finrank_groupCohomology_succ_eq_zero_of_neZero_card A 0,
    finrank_groupCohomology_succ_eq_zero_of_neZero_card A 1,
    finrank_groupCohomology_zero_eq_finrank_invariants, h0, finrank_bot]
  simp

/-- Additivity of $G$-invariant dimension along a short exact sequence
$0 \to X_1 \to X_2 \to X_3 \to 0$ with finite-dimensional $X_2$ when $H^0(G, X_2) \to H^0(G, X_3)$
is surjective: $\dim_k X_2^G = \dim_k X_1^G + \dim_k X_3^G$. -/
theorem finrank_invariants_shortExact_of_epi {k G : Type u} [Field k] [Group G]
    {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    [FiniteDimensional k X.X₂.V] [Epi (map (.id G) X.g 0)] :
    Module.finrank k X.X₂.ρ.invariants =
      Module.finrank k X.X₁.ρ.invariants + Module.finrank k X.X₃.ρ.invariants := by
  have : Mono X.f := hX.mono_f
  have : Mono (mapShortComplex₂ X 0).f :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 (by simp)
  have : Epi (mapShortComplex₂ X 0).g := ‹Epi (map (.id G) X.g 0)›
  have : FiniteDimensional k (mapShortComplex₂ X 0).X₂ :=
    finiteDimensional_groupCohomology_zero_of_finiteDimensional X.X₂
  have hS : (mapShortComplex₂ X 0).ShortExact :=
    ShortComplex.ShortExact.mk (mapShortComplex₂_exact hX 0)
  rw [← finrank_groupCohomology_zero_eq_finrank_invariants,
    ← finrank_groupCohomology_zero_eq_finrank_invariants,
    ← finrank_groupCohomology_zero_eq_finrank_invariants]
  exact hS.moduleCat_finrank_eq_add

/-- Exactness of invariants under Maschke's hypothesis ($|G| \ne 0$ in $k$, which forces $G$ to be
finite): $\dim_k X_2^G = \dim_k X_1^G + \dim_k X_3^G$ for every short exact sequence
$0 \to X_1 \to X_2 \to X_3 \to 0$ with finite-dimensional $X_2$. -/
theorem finrank_invariants_shortExact_of_neZero_card {k G : Type u} [Field k] [Group G]
    [NeZero (Nat.card G : k)]
    {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact) [FiniteDimensional k X.X₂.V] :
    Module.finrank k X.X₂.ρ.invariants =
      Module.finrank k X.X₁.ρ.invariants + Module.finrank k X.X₃.ρ.invariants := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : k) (by simp [h])
  have : Fintype G := Fintype.ofFinite G
  have : Invertible (Fintype.card G : k) :=
    invertibleOfNonzero (Nat.card_eq_fintype_card (α := G) ▸ NeZero.ne (Nat.card G : k))
  have : FiniteDimensional k (X.map (Rep.invariantsFunctor k G)).X₂ :=
    inferInstanceAs (FiniteDimensional k X.X₂.ρ.invariants)
  exact (hX.map_of_exact (Rep.invariantsFunctor k G)).moduleCat_finrank_eq_add

/-- Exactness of pulled-back local invariants along $f : G_v \to* G$ when $|G_v| \ne 0$ in $k$
(which forces $G_v$ to be finite):
$\dim_k (f^* X_2)^{G_v} = \dim_k (f^* X_1)^{G_v} + \dim_k (f^* X_3)^{G_v}$ for every short exact
sequence $0 \to X_1 \to X_2 \to X_3 \to 0$ with finite-dimensional $X_2$. -/
theorem finrank_comp_invariants_shortExact_of_neZero_card {k G Gv : Type u} [Field k]
    [Group G] [Group Gv] [NeZero (Nat.card Gv : k)]
    {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    [FiniteDimensional k X.X₂.V] (f : Gv →* G) :
    Module.finrank k (Representation.invariants (X.X₂.ρ.comp f)) =
      Module.finrank k (Representation.invariants (X.X₁.ρ.comp f)) +
        Module.finrank k (Representation.invariants (X.X₃.ρ.comp f)) := by
  have hY : (X.map (Rep.resFunctor f)).ShortExact := (Rep.shortExact_res f).mpr hX
  have : FiniteDimensional k (X.map (Rep.resFunctor f)).X₂.V := ‹FiniteDimensional k X.X₂.V›
  exact finrank_invariants_shortExact_of_neZero_card hY

/-- Additivity of `GaloisCohomology.signedArchimedeanDefect` along a short exact sequence
$0 \to X_1 \to X_2 \to X_3 \to 0$ with finite-dimensional $X_2$ when $|G_v| \ne 0$ in $k$ (which
forces $G_v$ to be finite). -/
theorem signedArchimedeanDefect_shortExact_of_neZero_card {k G Gv : Type u} [Field k]
    [Group G] [Group Gv] [NeZero (Nat.card Gv : k)]
    {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    [FiniteDimensional k X.X₂.V] (f : Gv →* G) (realPlaceCount : ℕ) :
    signedArchimedeanDefect X.X₂ f realPlaceCount =
      signedArchimedeanDefect X.X₁ f realPlaceCount +
        signedArchimedeanDefect X.X₃ f realPlaceCount := by
  simp only [signedArchimedeanDefect_apply, finrank_rep_shortExact hX,
    finrank_comp_invariants_shortExact_of_neZero_card hX f, Nat.cast_add]
  ring

/-- Additivity of `GaloisCohomology.archimedeanDefect` in $\mathbb{N}$ along a short exact sequence
$0 \to X_1 \to X_2 \to X_3 \to 0$ with finite-dimensional $X_2$ when $|G_v| \ne 0$ in $k$ (which
forces $G_v$ to be finite). -/
theorem archimedeanDefect_shortExact_of_neZero_card {k G Gv : Type u} [Field k]
    [Group G] [Group Gv] [NeZero (Nat.card Gv : k)]
    {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    [FiniteDimensional k X.X₂.V] (f : Gv →* G) (realPlaceCount : ℕ) :
    archimedeanDefect X.X₂ f realPlaceCount =
      archimedeanDefect X.X₁ f realPlaceCount +
        archimedeanDefect X.X₃ f realPlaceCount := by
  have : FiniteDimensional k X.X₁.V := finiteDimensional_X₁_of_shortExact hX
  have : FiniteDimensional k X.X₃.V := finiteDimensional_X₃_of_shortExact hX
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, natCast_archimedeanDefect, natCast_archimedeanDefect,
    natCast_archimedeanDefect]
  exact signedArchimedeanDefect_shortExact_of_neZero_card hX f realPlaceCount

/-- Extension closure of `GaloisCohomology.SatisfiesGlobalEulerPoincare` along a short exact
sequence $0 \to X_1 \to X_2 \to X_3 \to 0$ with surjective $H^2(G, X_2) \to H^2(G, X_3)$ when
$|G_v| \ne 0$ in $k$ (which forces $G_v$ to be finite): if $(X_1, f, d_{F^+})$ and
$(X_3, f, d_{F^+})$ satisfy the global Euler–Poincaré formula, then $X_2$ and $H^i(G, X_2)$
($i \in \{0, 1, 2\}$) are automatically finite-dimensional and $(X_2, f, d_{F^+})$ satisfies the
global Euler–Poincaré formula. -/
theorem satisfiesGlobalEulerPoincare_shortExact_X₂_of_neZero_card {k G Gv : Type u} [Field k]
    [Group G] [Group Gv] [NeZero (Nat.card Gv : k)]
    {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    (f : Gv →* G) (realPlaceCount : ℕ)
    [Epi (map (.id G) X.g 2)]
    [h1 : SatisfiesGlobalEulerPoincare X.X₁ f realPlaceCount]
    [h3 : SatisfiesGlobalEulerPoincare X.X₃ f realPlaceCount] :
    SatisfiesGlobalEulerPoincare X.X₂ f realPlaceCount := by
  have : FiniteDimensional k (X.map (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))).X₁ :=
    h1.finiteDimensional_V
  have : FiniteDimensional k (X.map (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))).X₃ :=
    h3.finiteDimensional_V
  have hV₂ : FiniteDimensional k X.X₂.V :=
    TauCeti.finiteDimensional_of_exact
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp
        (hX.exact.map (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))))
  have : FiniteDimensional k (groupCohomology X.X₁ 0) := h1.finiteDimensional_h0
  have : FiniteDimensional k (groupCohomology X.X₃ 0) := h3.finiteDimensional_h0
  have : FiniteDimensional k (groupCohomology X.X₂ 0) :=
    TauCeti.finiteDimensional_of_exact (f := (map (.id G) X.f 0).hom) (g := (map (.id G) X.g 0).hom)
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp (mapShortComplex₂_exact hX 0))
  have : FiniteDimensional k (groupCohomology X.X₁ 1) := h1.finiteDimensional_h1
  have : FiniteDimensional k (groupCohomology X.X₃ 1) := h3.finiteDimensional_h1
  have hH1₂ : FiniteDimensional k (groupCohomology X.X₂ 1) :=
    TauCeti.finiteDimensional_of_exact (f := (map (.id G) X.f 1).hom) (g := (map (.id G) X.g 1).hom)
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp (mapShortComplex₂_exact hX 1))
  have : FiniteDimensional k (groupCohomology X.X₁ 2) := h1.finiteDimensional_h2
  have : FiniteDimensional k (groupCohomology X.X₃ 2) := h3.finiteDimensional_h2
  have hH2₂ : FiniteDimensional k (groupCohomology X.X₂ 2) :=
    TauCeti.finiteDimensional_of_exact (f := (map (.id G) X.f 2).hom) (g := (map (.id G) X.g 2).hom)
      ((ShortExact.moduleCat_exact_iff_function_exact _).mp (mapShortComplex₂_exact hX 2))
  have hχ := localEulerPoincareChar_shortExact_of_epi hX
  simp only [localEulerPoincareChar_apply] at hχ
  have hd := signedArchimedeanDefect_shortExact_of_neZero_card hX f realPlaceCount
  have hEP₁ :=
    ((satisfiesGlobalEulerPoincare_iff_signedArchimedeanDefect X.X₁ f realPlaceCount).mp h1).2.2.2
  have hEP₃ :=
    ((satisfiesGlobalEulerPoincare_iff_signedArchimedeanDefect X.X₃ f realPlaceCount).mp h3).2.2.2
  rw [satisfiesGlobalEulerPoincare_iff_signedArchimedeanDefect]
  refine ⟨hV₂, hH1₂, hH2₂, ?_⟩
  linarith

end MaschkeVanishing

end GaloisCohomology
