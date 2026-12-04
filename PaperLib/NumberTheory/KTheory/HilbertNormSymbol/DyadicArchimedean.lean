module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import PaperLib.NumberTheory.HilbertSymbol.Henselian
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
public import TauCeti.RingTheory.RootsOfUnity.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.HilbertSymbol.IsAlgClosed
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Wild Dyadic and Archimedean Local Hilbert Norm Residue Symbols

Following J. Milnor (*Introduction to Algebraic K-Theory*, §11) and C. C. Moore
(*Publ. Math. IHÉS* 35, 1968, §§2–3), this module constructs and classifies the local Hilbert
norm residue symbols valued in the group of $m$-th roots of unity $\mu_m(F_v)$ (`rootsOfUnity`)
at the Archimedean completions $F_v = \mathbb{R}$ ($m = 2$) and $F_v = \mathbb{C}$ ($m \ge 1$)
and at the wild dyadic completion $F_v = \mathbb{Q}_2$ ($m = 2$):

1. **Canonical sign-to-$\mu_2(F)$ isomorphism**: over any field $F$ with $2 \neq 0$, the integer
   unit inclusion $\mathbb{Z}^\times \to \mu_2(F)$ sending $\pm 1 \mapsto \pm 1$ is a
   multiplicative group isomorphism (`intUnitsEquivRootsOfUnityTwo`), and $|\mu_2(F)| = 2$.
2. **Real Archimedean local Hilbert norm residue symbol ($\mathbb{R}$, $m = 2$)**: closed sign
   formula, Steinberg symbol law, surjective descent $K_2^{\mathrm{M}}(\mathbb{R}) \to
   \mu_2(\mathbb{R})$ (`realHilbertK2Hom`), concrete values $(-1, -1)_{\mathbb{R}} = -1$ and
   $(-1, 2)_{\mathbb{R}} = 1$, full local nondegeneracy modulo $(\mathbb{R}^\times)^2$, and
   sharpness both for $m = 4$ ($|\mu_4(\mathbb{R})| = 2 \neq 4$) and over the non-local formal
   Laurent series field $\mathbb{R}((X))$.
3. **Complex Archimedean local Hilbert norm residue symbol ($\mathbb{C}$, $m \ge 1$)**: existence
   of $m$-th roots in $\mathbb{C}^\times$, cardinality $|\mu_m(\mathbb{C})| = m$, uniqueness of
   the trivial Steinberg symbol into $\mu_m(\mathbb{C})$, triviality on
   $K_2^{\mathrm{M}}(\mathbb{C})$, and the exact local nondegeneracy equivalence on
   $\mathbb{C}^\times$.
4. **Wild dyadic local Hilbert norm residue symbol ($\mathbb{Q}_2$, $m = 2$)**: Serre's explicit
   formula in $\mu_2(\mathbb{Q}_2)$, the Steinberg symbol law $(a, 1 - a)_2 = 1$ and
   bimultiplicativity, surjective descent $K_2^{\mathrm{M}}(\mathbb{Q}_2) \to \mu_2(\mathbb{Q}_2)$
   (`dyadicHilbertK2Hom`), concrete evaluations $(-1, -1)_2 = -1$, $(-1, 2)_2 = 1$,
   $(-1, 5)_2 = 1$, $(2, 5)_2 = -1$, and $(2, 7)_2 = 1$, and full local nondegeneracy modulo
   $(\mathbb{Q}_2^\times)^2$ on $\mathbb{Q}_2^\times$, on the generator triple $\{-1, 2, 5\}$,
   and across the eight square-class representatives $\{\pm 1, \pm 5, \pm 2, \pm 10\}$.

## Main declarations

- `NumberTheory.KTheory.DyadicArchimedean.intUnitsToRootsOfUnityTwo`,
  `NumberTheory.KTheory.DyadicArchimedean.intUnitsEquivRootsOfUnityTwo`,
  `NumberTheory.KTheory.DyadicArchimedean.natCard_rootsOfUnity_two`,
  `NumberTheory.KTheory.DyadicArchimedean.isSteinbergSymbol_comp_monoidHom`.
- `NumberTheory.KTheory.DyadicArchimedean.realHilbertNormSymbol`,
  `NumberTheory.KTheory.DyadicArchimedean.realHilbertNormSymbol_eq_ite`,
  `NumberTheory.KTheory.DyadicArchimedean.isSteinbergSymbol_realHilbertNormSymbol`,
  `NumberTheory.KTheory.DyadicArchimedean.realHilbertK2Hom`,
  `NumberTheory.KTheory.DyadicArchimedean.realHilbertK2Hom_surjective`,
  `NumberTheory.KTheory.DyadicArchimedean.forall_realHilbertNormSymbol_eq_one_iff_exists_sq`,
  `NumberTheory.KTheory.DyadicArchimedean.forall_realHilbertNormSymbol_eq_one_iff_pos`,
  `NumberTheory.KTheory.DyadicArchimedean.rootsOfUnity_four_real_eq_two`,
  `NumberTheory.KTheory.DyadicArchimedean.natCard_rootsOfUnity_four_real`,
  `NumberTheory.KTheory.DyadicArchimedean.not_isSteinbergSymbol_laurentSeries_real`.
- `NumberTheory.KTheory.DyadicArchimedean.complexHilbertNormSymbol`,
  `NumberTheory.KTheory.DyadicArchimedean.exists_pow_eq_complex_units`,
  `NumberTheory.KTheory.DyadicArchimedean.natCard_rootsOfUnity_complex`,
  `NumberTheory.KTheory.DyadicArchimedean.isSteinbergSymbol_complexHilbertNormSymbol`,
  `NumberTheory.KTheory.DyadicArchimedean.eq_complexHilbertNormSymbol_of_isSteinbergSymbol`,
  `NumberTheory.KTheory.DyadicArchimedean.complexHilbertK2Hom`,
  `NumberTheory.KTheory.DyadicArchimedean.forall_complexHilbertNormSymbol_eq_one_iff_exists_pow`.
- `NumberTheory.KTheory.DyadicArchimedean.dyadicHilbertNormSymbol`,
  `NumberTheory.KTheory.DyadicArchimedean.dyadicHilbertNormSymbol_eq_serre`,
  `NumberTheory.KTheory.DyadicArchimedean.isSteinbergSymbol_dyadicHilbertNormSymbol`,
  `NumberTheory.KTheory.DyadicArchimedean.dyadicHilbertK2Hom`,
  `NumberTheory.KTheory.DyadicArchimedean.dyadicHilbertK2Hom_surjective`,
  `NumberTheory.KTheory.DyadicArchimedean.forall_dyadicHilbertNormSymbol_eq_one_iff_exists_sq`,
  `NumberTheory.KTheory.DyadicArchimedean.dyadicHilbertNormSymbol_generators_eq_one_iff_exists_sq`.
-/

@[expose] public section

open scoped LaurentSeries

namespace NumberTheory.KTheory.DyadicArchimedean

/-! ### 1. Canonical Sign-to-$\mu_2(F)$ Isomorphism and Steinberg Covariance -/

section SignToRootsOfUnityTwo

/-- Every integer unit mapped into a commutative ring $R$ lies in $\mu_2(R)$. -/
theorem mem_rootsOfUnity_two_units_map_intCast {R : Type*} [CommRing R] (u : ℤˣ) :
    Units.map (Int.castRingHom R : ℤ →* R) u ∈ rootsOfUnity 2 R := by
  rw [mem_rootsOfUnity, ← map_pow, Int.units_sq, map_one]

/-- The canonical monoid homomorphism $\mathbb{Z}^\times \to \mu_2(R)$ sending $1 \mapsto 1$ and
$-1 \mapsto -1$ in any commutative ring $R$. -/
def intUnitsToRootsOfUnityTwo (R : Type*) [CommRing R] : ℤˣ →* rootsOfUnity 2 R :=
  (Units.map (Int.castRingHom R : ℤ →* R)).codRestrict (rootsOfUnity 2 R)
    mem_rootsOfUnity_two_units_map_intCast

/-- Explicit unfolding of `intUnitsToRootsOfUnityTwo`. -/
theorem intUnitsToRootsOfUnityTwo_def (R : Type*) [CommRing R] :
    intUnitsToRootsOfUnityTwo R =
      (Units.map (Int.castRingHom R : ℤ →* R)).codRestrict (rootsOfUnity 2 R)
        mem_rootsOfUnity_two_units_map_intCast :=
  rfl

/-- Coercion of `intUnitsToRootsOfUnityTwo R u` to $R^\times$ agrees with the integer-cast unit
homomorphism. -/
@[simp]
theorem coe_intUnitsToRootsOfUnityTwo_apply (R : Type*) [CommRing R] (u : ℤˣ) :
    (intUnitsToRootsOfUnityTwo R u : Rˣ) = Units.map (Int.castRingHom R : ℤ →* R) u :=
  rfl

/-- `intUnitsToRootsOfUnityTwo R` sends $-1 \in \mathbb{Z}^\times$ to the square root of unity
`-1` (`TauCeti.negOneRootsOfUnity`). -/
@[simp]
theorem intUnitsToRootsOfUnityTwo_neg_one (R : Type*) [CommRing R] :
    intUnitsToRootsOfUnityTwo R (-1) = TauCeti.negOneRootsOfUnity := by
  apply Subtype.ext
  apply Units.ext
  simp

/-- Over any field $F$ with $2 \neq 0$, the canonical sign homomorphism
`intUnitsToRootsOfUnityTwo F` is bijective onto $\mu_2(F)$. -/
theorem intUnitsToRootsOfUnityTwo_bijective (F : Type*) [Field F] [NeZero (2 : F)] :
    Function.Bijective (intUnitsToRootsOfUnityTwo F) := by
  have hne : (TauCeti.negOneRootsOfUnity : rootsOfUnity 2 F) ≠ 1 :=
    TauCeti.negOneRootsOfUnity_ne_one (NeZero.ne (2 : F))
  constructor
  · intro u v huv
    rcases Int.units_eq_one_or u with rfl | rfl
    · rcases Int.units_eq_one_or v with rfl | rfl
      · rfl
      · rw [map_one, intUnitsToRootsOfUnityTwo_neg_one] at huv
        exact absurd huv.symm hne
    · rcases Int.units_eq_one_or v with rfl | rfl
      · rw [intUnitsToRootsOfUnityTwo_neg_one, map_one] at huv
        exact absurd huv hne
      · rfl
  · intro ζ
    rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity ζ with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, intUnitsToRootsOfUnityTwo_neg_one F⟩

/-- **Canonical sign-to-$\mu_2(F)$ isomorphism**: over any field $F$ in which $2 \neq 0$,
$\mathbb{Z}^\times \simeq_* \mu_2(F)$ sending $1 \mapsto 1$ and $-1 \mapsto -1$. -/
noncomputable def intUnitsEquivRootsOfUnityTwo (F : Type*) [Field F] [NeZero (2 : F)] :
    ℤˣ ≃* rootsOfUnity 2 F :=
  MulEquiv.ofBijective (intUnitsToRootsOfUnityTwo F) (intUnitsToRootsOfUnityTwo_bijective F)

/-- Explicit unfolding of `intUnitsEquivRootsOfUnityTwo`. -/
theorem intUnitsEquivRootsOfUnityTwo_def (F : Type*) [Field F] [NeZero (2 : F)] :
    intUnitsEquivRootsOfUnityTwo F =
      MulEquiv.ofBijective (intUnitsToRootsOfUnityTwo F)
        (intUnitsToRootsOfUnityTwo_bijective F) :=
  rfl

/-- Coercion of `intUnitsEquivRootsOfUnityTwo F u` to $F^\times$ is the integer-cast unit map. -/
@[simp]
theorem coe_intUnitsEquivRootsOfUnityTwo_apply (F : Type*) [Field F] [NeZero (2 : F)] (u : ℤˣ) :
    (intUnitsEquivRootsOfUnityTwo F u : Fˣ) = Units.map (Int.castRingHom F : ℤ →* F) u :=
  rfl

/-- `intUnitsEquivRootsOfUnityTwo F` sends $-1 \in \mathbb{Z}^\times$ to
`TauCeti.negOneRootsOfUnity`. -/
@[simp]
theorem intUnitsEquivRootsOfUnityTwo_neg_one (F : Type*) [Field F] [NeZero (2 : F)] :
    intUnitsEquivRootsOfUnityTwo F (-1) = TauCeti.negOneRootsOfUnity :=
  intUnitsToRootsOfUnityTwo_neg_one F

/-- The inverse of `intUnitsEquivRootsOfUnityTwo F` sends `TauCeti.negOneRootsOfUnity` to $-1$. -/
@[simp]
theorem intUnitsEquivRootsOfUnityTwo_symm_negOneRootsOfUnity (F : Type*) [Field F]
    [NeZero (2 : F)] :
    (intUnitsEquivRootsOfUnityTwo F).symm TauCeti.negOneRootsOfUnity = -1 := by
  rw [← intUnitsEquivRootsOfUnityTwo_neg_one F]
  exact (intUnitsEquivRootsOfUnityTwo F).symm_apply_apply (-1)

/-- `intUnitsEquivRootsOfUnityTwo F u = 1` holds if and only if $u = 1$. -/
theorem intUnitsEquivRootsOfUnityTwo_eq_one_iff (F : Type*) [Field F] [NeZero (2 : F)]
    (u : ℤˣ) :
    intUnitsEquivRootsOfUnityTwo F u = 1 ↔ u = 1 :=
  map_eq_one_iff (intUnitsEquivRootsOfUnityTwo F) (intUnitsEquivRootsOfUnityTwo F).injective

/-- `intUnitsEquivRootsOfUnityTwo F u = -1` in $\mu_2(F)$ holds if and only if $u = -1$. -/
theorem intUnitsEquivRootsOfUnityTwo_eq_negOneRootsOfUnity_iff (F : Type*) [Field F]
    [NeZero (2 : F)] (u : ℤˣ) :
    intUnitsEquivRootsOfUnityTwo F u = TauCeti.negOneRootsOfUnity ↔ u = -1 := by
  rw [← intUnitsEquivRootsOfUnityTwo_neg_one F]
  exact (intUnitsEquivRootsOfUnityTwo F).injective.eq_iff

/-- Over any field $F$ with $2 \neq 0$, the group $\mu_2(F)$ has cardinality $2$. -/
theorem natCard_rootsOfUnity_two (F : Type*) [Field F] [NeZero (2 : F)] :
    Nat.card (rootsOfUnity 2 F) = 2 :=
  TauCeti.card_rootsOfUnity_two (NeZero.ne (2 : F))

/-- Post-composing a Steinberg symbol $s : K^\times \times K^\times \to A$ with a group
homomorphism $\varphi : A \to_* B$ yields a Steinberg symbol into $B$. -/
theorem isSteinbergSymbol_comp_monoidHom {K A B : Type*} [Field K] [CommGroup A] [CommGroup B]
    (φ : A →* B) {s : Kˣ → Kˣ → A} (hs : TauCeti.IsSteinbergSymbol s) :
    TauCeti.IsSteinbergSymbol (fun a b ↦ φ (s a b)) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a h ↦ ?_⟩
  · rw [hs.map_mul_left, map_mul]
  · rw [hs.map_mul_right, map_mul]
  · rw [hs.map_steinberg a h, map_one]

end SignToRootsOfUnityTwo

/-! ### 2. Real Archimedean Local Hilbert Norm Residue Symbol ($F_v = \mathbb{R}$, $m = 2$) -/

section RealArchimedean

/-- **Real Archimedean local Hilbert norm residue symbol** $(\cdot, \cdot)_{\mathbb{R}} :
\mathbb{R}^\times \times \mathbb{R}^\times \to \mu_2(\mathbb{R})$, obtained by transporting
`TauCeti.hilbertSymbol` along `intUnitsEquivRootsOfUnityTwo ℝ`. -/
noncomputable def realHilbertNormSymbol (a b : ℝˣ) : rootsOfUnity 2 ℝ :=
  intUnitsEquivRootsOfUnityTwo ℝ (TauCeti.hilbertSymbol a b)

/-- Explicit unfolding of `realHilbertNormSymbol`. -/
theorem realHilbertNormSymbol_def (a b : ℝˣ) :
    realHilbertNormSymbol a b = intUnitsEquivRootsOfUnityTwo ℝ (TauCeti.hilbertSymbol a b) :=
  rfl

/-- Coercing `realHilbertNormSymbol a b` to $\mathbb{R}^\times$ gives the cast of
`TauCeti.hilbertSymbol a b`. -/
@[simp]
theorem coe_realHilbertNormSymbol (a b : ℝˣ) :
    (realHilbertNormSymbol a b : ℝˣ) =
      Units.map (Int.castRingHom ℝ : ℤ →* ℝ) (TauCeti.hilbertSymbol a b) :=
  rfl

/-- The canonical unit $2 \in \mathbb{R}^\times$. -/
noncomputable def realUnitTwo : ℝˣ :=
  Units.mk0 2 two_ne_zero

/-- Explicit unfolding of `realUnitTwo`. -/
theorem realUnitTwo_def : realUnitTwo = Units.mk0 (2 : ℝ) two_ne_zero :=
  rfl

/-- Coercion of `realUnitTwo` to $\mathbb{R}$ equals $2$. -/
@[simp]
theorem val_realUnitTwo : ((realUnitTwo : ℝˣ) : ℝ) = 2 :=
  rfl

/-- **Closed sign characterization of the real Hilbert norm residue symbol**:
$(a, b)_{\mathbb{R}} = -1$ in $\mu_2(\mathbb{R})$ when $a < 0$ and $b < 0$, and $1$ otherwise. -/
theorem realHilbertNormSymbol_eq_ite (a b : ℝˣ) :
    realHilbertNormSymbol a b =
      if (a : ℝ) < 0 ∧ (b : ℝ) < 0 then TauCeti.negOneRootsOfUnity else 1 := by
  rw [realHilbertNormSymbol_def, TauCeti.hilbertSymbol_real]
  split_ifs
  · exact intUnitsEquivRootsOfUnityTwo_neg_one ℝ
  · exact map_one _

/-- $(a, b)_{\mathbb{R}} = -1$ in $\mu_2(\mathbb{R})$ if and only if $a < 0$ and $b < 0$. -/
theorem realHilbertNormSymbol_eq_negOneRootsOfUnity_iff (a b : ℝˣ) :
    realHilbertNormSymbol a b = TauCeti.negOneRootsOfUnity ↔ (a : ℝ) < 0 ∧ (b : ℝ) < 0 := by
  rw [realHilbertNormSymbol_def, intUnitsEquivRootsOfUnityTwo_eq_negOneRootsOfUnity_iff,
    TauCeti.hilbertSymbol_real_eq_neg_one_iff]

/-- $(a, b)_{\mathbb{R}} = 1$ in $\mu_2(\mathbb{R})$ if and only if $0 < a$ or $0 < b$. -/
theorem realHilbertNormSymbol_eq_one_iff (a b : ℝˣ) :
    realHilbertNormSymbol a b = 1 ↔ 0 < (a : ℝ) ∨ 0 < (b : ℝ) := by
  rw [realHilbertNormSymbol_def, intUnitsEquivRootsOfUnityTwo_eq_one_iff,
    TauCeti.hilbertSymbol_real_eq_one_iff]

/-- Norm-equation criterion: $(a, b)_{\mathbb{R}} = 1$ if and only if $b = x^2 - a y^2$ is
solvable in $\mathbb{R}$. -/
theorem realHilbertNormSymbol_eq_one_iff_exists_norm (a b : ℝˣ) :
    realHilbertNormSymbol a b = 1 ↔ ∃ x y : ℝ, (b : ℝ) = x ^ 2 - a * y ^ 2 := by
  rw [realHilbertNormSymbol_def, intUnitsEquivRootsOfUnityTwo_eq_one_iff,
    TauCeti.hilbertSymbol_eq_one_iff]

/-- **Steinberg symbol theorem over $\mathbb{R}$**: `realHilbertNormSymbol` is a Steinberg symbol
into $\mu_2(\mathbb{R})$. -/
theorem isSteinbergSymbol_realHilbertNormSymbol :
    TauCeti.IsSteinbergSymbol realHilbertNormSymbol :=
  isSteinbergSymbol_comp_monoidHom (intUnitsEquivRootsOfUnityTwo ℝ).toMonoidHom
    TauCeti.isSteinbergSymbol_hilbertSymbol_real

/-- Left multiplicativity of `realHilbertNormSymbol`. -/
@[simp]
theorem realHilbertNormSymbol_mul_left (a₁ a₂ b : ℝˣ) :
    realHilbertNormSymbol (a₁ * a₂) b =
      realHilbertNormSymbol a₁ b * realHilbertNormSymbol a₂ b :=
  isSteinbergSymbol_realHilbertNormSymbol.map_mul_left a₁ a₂ b

/-- Right multiplicativity of `realHilbertNormSymbol`. -/
@[simp]
theorem realHilbertNormSymbol_mul_right (a b₁ b₂ : ℝˣ) :
    realHilbertNormSymbol a (b₁ * b₂) =
      realHilbertNormSymbol a b₁ * realHilbertNormSymbol a b₂ :=
  isSteinbergSymbol_realHilbertNormSymbol.map_mul_right a b₁ b₂

/-- Symmetry of `realHilbertNormSymbol`: $(a, b)_{\mathbb{R}} = (b, a)_{\mathbb{R}}$. -/
theorem realHilbertNormSymbol_comm (a b : ℝˣ) :
    realHilbertNormSymbol a b = realHilbertNormSymbol b a := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [realHilbertNormSymbol_def, realHilbertNormSymbol_def, TauCeti.hilbertSymbol_comm]

/-- The group homomorphism $\mathrm{Multiplicative}(K_2^{\mathrm{M}}(\mathbb{R})) \to_*
\mu_2(\mathbb{R})$ descended from `realHilbertNormSymbol` via Moore–Milnor Steinberg
universality. -/
noncomputable def realHilbertK2Hom :
    Multiplicative (MilnorKTheory.MilnorKGroup ℝ 2) →* rootsOfUnity 2 ℝ :=
  (MilnorKTheory.steinbergSymbolEquiv ℝ (rootsOfUnity 2 ℝ)).symm
    ⟨realHilbertNormSymbol, isSteinbergSymbol_realHilbertNormSymbol⟩

/-- Explicit unfolding of `realHilbertK2Hom`. -/
theorem realHilbertK2Hom_def :
    realHilbertK2Hom =
      (MilnorKTheory.steinbergSymbolEquiv ℝ (rootsOfUnity 2 ℝ)).symm
        ⟨realHilbertNormSymbol, isSteinbergSymbol_realHilbertNormSymbol⟩ :=
  rfl

/-- Evaluation of `realHilbertK2Hom` on a Milnor symbol $\{a, b\} \in K_2^{\mathrm{M}}(\mathbb{R})$
recovers $(a, b)_{\mathbb{R}}$. -/
@[simp]
theorem realHilbertK2Hom_ofAdd_symbol₂ (a b : ℝˣ) :
    realHilbertK2Hom (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) =
      realHilbertNormSymbol a b :=
  MilnorKTheory.steinbergSymbolEquiv_symm_apply_symbol₂ ℝ (rootsOfUnity 2 ℝ)
    ⟨realHilbertNormSymbol, isSteinbergSymbol_realHilbertNormSymbol⟩ a b

/-- Concrete evaluation $(-1, -1)_{\mathbb{R}} = -1$ in $\mu_2(\mathbb{R})$. -/
@[simp]
theorem realHilbertNormSymbol_neg_one_neg_one :
    realHilbertNormSymbol (-1 : ℝˣ) (-1 : ℝˣ) = TauCeti.negOneRootsOfUnity := by
  rw [realHilbertNormSymbol_eq_negOneRootsOfUnity_iff]
  norm_num

/-- Concrete evaluation $(-1, 2)_{\mathbb{R}} = 1$ in $\mu_2(\mathbb{R})$. -/
@[simp]
theorem realHilbertNormSymbol_neg_one_two :
    realHilbertNormSymbol (-1 : ℝˣ) realUnitTwo = 1 := by
  rw [realHilbertNormSymbol_eq_one_iff]
  right
  rw [val_realUnitTwo]
  norm_num

/-- **Surjectivity of the real $K_2$ norm residue map**: `realHilbertK2Hom` surjects onto
$\mu_2(\mathbb{R})$. -/
theorem realHilbertK2Hom_surjective : Function.Surjective realHilbertK2Hom := by
  intro ζ
  rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity ζ with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨Multiplicative.ofAdd (MilnorKTheory.symbol₂ (-1 : ℝˣ) (-1 : ℝˣ)), ?_⟩
    rw [realHilbertK2Hom_ofAdd_symbol₂, realHilbertNormSymbol_neg_one_neg_one]

/-- The Milnor symbol $\{-1, -1\} \in K_2^{\mathrm{M}}(\mathbb{R})$ is nonzero. -/
theorem symbol₂_neg_one_ne_zero_real :
    MilnorKTheory.symbol₂ (-1 : ℝˣ) (-1 : ℝˣ) ≠ 0 := by
  intro h0
  have h1 : realHilbertK2Hom
      (Multiplicative.ofAdd (MilnorKTheory.symbol₂ (-1 : ℝˣ) (-1 : ℝˣ))) = 1 := by
    rw [h0, ofAdd_zero, map_one]
  rw [realHilbertK2Hom_ofAdd_symbol₂, realHilbertNormSymbol_neg_one_neg_one] at h1
  exact TauCeti.negOneRootsOfUnity_ne_one (two_ne_zero : (2 : ℝ) ≠ 0) h1

/-- **Full local nondegeneracy on $\mathbb{R}^\times$ (positivity form)**:
$(\forall b \in \mathbb{R}^\times,\ (a, b)_{\mathbb{R}} = 1) \iff 0 < a$. -/
theorem forall_realHilbertNormSymbol_eq_one_iff_pos (a : ℝˣ) :
    (∀ b : ℝˣ, realHilbertNormSymbol a b = 1) ↔ (0 : ℝ) < a := by
  constructor
  · intro ha
    have hneg := (realHilbertNormSymbol_eq_one_iff a (-1)).mp (ha (-1))
    rcases hneg with hpos | hbad
    · exact hpos
    · norm_num at hbad
  · intro ha b
    exact (realHilbertNormSymbol_eq_one_iff a b).mpr (Or.inl ha)

/-- **Full local nondegeneracy on $\mathbb{R}^\times$ (square-class form)**:
$(\forall b \in \mathbb{R}^\times,\ (a, b)_{\mathbb{R}} = 1) \iff \exists c \in \mathbb{R}^\times,
c^2 = a$. -/
theorem forall_realHilbertNormSymbol_eq_one_iff_exists_sq (a : ℝˣ) :
    (∀ b : ℝˣ, realHilbertNormSymbol a b = 1) ↔ ∃ c : ℝˣ, c ^ 2 = a := by
  rw [forall_realHilbertNormSymbol_eq_one_iff_pos]
  constructor
  · intro ha
    have hs0 : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    refine ⟨Units.mk0 (Real.sqrt (a : ℝ)) hs0, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Real.sq_sqrt ha.le]
  · rintro ⟨c, rfl⟩
    rw [Units.val_pow_eq_pow_val]
    exact sq_pos_of_ne_zero c.ne_zero

/-- Sharpness of the root-of-unity order over $\mathbb{R}$: $\mu_4(\mathbb{R}) = \mu_2(\mathbb{R})$
because every fourth root of unity in $\mathbb{R}$ has nonnegative square equal to $1$. -/
theorem rootsOfUnity_four_real_eq_two :
    rootsOfUnity 4 ℝ = rootsOfUnity 2 ℝ := by
  apply le_antisymm
  · intro ζ hζ
    rw [mem_rootsOfUnity] at hζ ⊢
    have hval4 : ((ζ : ℝˣ) : ℝ) ^ 4 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hζ
    have hval2 : ((ζ : ℝˣ) : ℝ) ^ 2 = 1 := by
      nlinarith [sq_nonneg ((ζ : ℝˣ) : ℝ)]
    exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using hval2)
  · exact rootsOfUnity_le_of_dvd (by decide : 2 ∣ 4)

/-- $|\mu_4(\mathbb{R})| = 2$: the real field contains only two fourth roots of unity. -/
theorem natCard_rootsOfUnity_four_real :
    Nat.card (rootsOfUnity 4 ℝ) = 2 := by
  rw [rootsOfUnity_four_real_eq_two]
  exact natCard_rootsOfUnity_two ℝ

/-- Sharpness witness: $|\mu_4(\mathbb{R})| \neq 4$, so $\mathbb{R}$ does not contain $\mu_4$. -/
theorem natCard_rootsOfUnity_four_real_ne_four :
    Nat.card (rootsOfUnity 4 ℝ) ≠ 4 := by
  rw [natCard_rootsOfUnity_four_real]
  decide

/-- $\mathbb{R}$ contains no primitive fourth root of unity. -/
theorem not_exists_isPrimitiveRoot_four_real :
    ¬ ∃ ζ : ℝ, IsPrimitiveRoot ζ 4 := by
  rintro ⟨ζ, hζ⟩
  exact natCard_rootsOfUnity_four_real_ne_four hζ.card_rootsOfUnity

/-- Explicit failure of right multiplicativity of the $\mu_2(\mathbb{R}((X)))$-valued quadratic
Hilbert symbol on the non-local Henselian field $\mathbb{R}((X))$ at $(-1, (-1) \cdot X)$. -/
theorem laurentSeries_real_hilbertNormSymbol_mul_X_ne :
    intUnitsEquivRootsOfUnityTwo ℝ⸨X⸩
        (TauCeti.hilbertSymbol (-1 : ℝ⸨X⸩ˣ) ((-1 : ℝ⸨X⸩ˣ) * TauCeti.laurentSeriesUnitX ℝ)) ≠
      intUnitsEquivRootsOfUnityTwo ℝ⸨X⸩ (TauCeti.hilbertSymbol (-1 : ℝ⸨X⸩ˣ) (-1 : ℝ⸨X⸩ˣ)) *
        intUnitsEquivRootsOfUnityTwo ℝ⸨X⸩
          (TauCeti.hilbertSymbol (-1 : ℝ⸨X⸩ˣ) (TauCeti.laurentSeriesUnitX ℝ)) := by
  rw [← map_mul]
  intro heq
  exact TauCeti.hilbertSymbol_laurentSeries_real_neg_one_mul_X_ne
    ((intUnitsEquivRootsOfUnityTwo ℝ⸨X⸩).injective heq)

/-- Sharpness of the local-field hypothesis: over the non-local formal Laurent series field
$\mathbb{R}((X))$, the $\mu_2(\mathbb{R}((X)))$-valued quadratic Hilbert symbol is **not** a
Steinberg symbol. -/
theorem not_isSteinbergSymbol_laurentSeries_real :
    ¬ TauCeti.IsSteinbergSymbol
      (fun a b : ℝ⸨X⸩ˣ ↦ intUnitsEquivRootsOfUnityTwo ℝ⸨X⸩ (TauCeti.hilbertSymbol a b)) := by
  intro hs
  exact laurentSeries_real_hilbertNormSymbol_mul_X_ne
    (hs.map_mul_right (-1 : ℝ⸨X⸩ˣ) (-1 : ℝ⸨X⸩ˣ) (TauCeti.laurentSeriesUnitX ℝ))

/-- Companion non-locality witness: $\mathbb{R}((X))$ fails Hilbert bimultiplicativity. -/
theorem not_isHilbertBimultiplicative_laurentSeries_real_witness :
    ¬ TauCeti.IsHilbertBimultiplicative ℝ⸨X⸩ :=
  TauCeti.not_isHilbertBimultiplicative_laurentSeries_real

end RealArchimedean

/-! ### 3. Complex Archimedean Local Hilbert Norm Residue Symbol ($F_v = \mathbb{C}$, $m \ge 1$) -/

section ComplexArchimedean

/-- **Complex Archimedean $m$-th local Hilbert norm residue symbol**
$(\cdot, \cdot)_{m, \mathbb{C}} : \mathbb{C}^\times \times \mathbb{C}^\times \to
\mu_m(\mathbb{C})$, identically equal to $1$. -/
def complexHilbertNormSymbol (m : ℕ) : ℂˣ → ℂˣ → rootsOfUnity m ℂ :=
  fun _ _ ↦ 1

/-- Explicit unfolding of `complexHilbertNormSymbol`. -/
theorem complexHilbertNormSymbol_def (m : ℕ) :
    complexHilbertNormSymbol m = fun _ _ ↦ (1 : rootsOfUnity m ℂ) :=
  rfl

/-- Pointwise evaluation of `complexHilbertNormSymbol`. -/
@[simp]
theorem complexHilbertNormSymbol_apply (m : ℕ) (a b : ℂˣ) :
    complexHilbertNormSymbol m a b = 1 :=
  rfl

/-- Because $\mathbb{C}$ is algebraically closed, every unit $a \in \mathbb{C}^\times$ is an $m$-th
power in $\mathbb{C}^\times$ for every $m \ge 1$. -/
theorem exists_pow_eq_complex_units (m : ℕ) [NeZero m] (a : ℂˣ) :
    ∃ c : ℂˣ, c ^ m = a := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (NeZero.pos m)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m)] at hz
    exact a.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

/-- Over $\mathbb{C}$, the group $\mu_m(\mathbb{C})$ of $m$-th roots of unity has cardinality $m$
for every $m \ge 1$. -/
theorem natCard_rootsOfUnity_complex (m : ℕ) [NeZero m] :
    Nat.card (rootsOfUnity m ℂ) = m :=
  (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).card_rootsOfUnity

/-- `complexHilbertNormSymbol m` is a Steinberg symbol on $\mathbb{C}^\times$. -/
theorem isSteinbergSymbol_complexHilbertNormSymbol (m : ℕ) :
    TauCeti.IsSteinbergSymbol (complexHilbertNormSymbol m) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  exact ⟨fun _ _ _ ↦ (mul_one 1).symm, fun _ _ _ ↦ (mul_one 1).symm, fun _ _ ↦ rfl⟩

/-- **Uniqueness of the $\mu_m(\mathbb{C})$-valued Steinberg symbol**: because $\mathbb{C}^\times$
is $m$-divisible for $m \ge 1$ and $\mu_m(\mathbb{C})$ has exponent dividing $m$, every Steinberg
symbol $\mathbb{C}^\times \times \mathbb{C}^\times \to \mu_m(\mathbb{C})$ equals
`complexHilbertNormSymbol m`. -/
theorem eq_complexHilbertNormSymbol_of_isSteinbergSymbol (m : ℕ) [NeZero m]
    {s : ℂˣ → ℂˣ → rootsOfUnity m ℂ} (hs : TauCeti.IsSteinbergSymbol s) :
    s = complexHilbertNormSymbol m := by
  funext a b
  obtain ⟨c, rfl⟩ := exists_pow_eq_complex_units m a
  rw [hs.map_pow_left, complexHilbertNormSymbol_apply]
  exact Subtype.ext ((mem_rootsOfUnity m (s c b : ℂˣ)).mp (s c b).2)

/-- The induced homomorphism $\mathrm{Multiplicative}(K_2^{\mathrm{M}}(\mathbb{C})) \to_*
\mu_m(\mathbb{C})$ attached to `complexHilbertNormSymbol m`. -/
noncomputable def complexHilbertK2Hom (m : ℕ) :
    Multiplicative (MilnorKTheory.MilnorKGroup ℂ 2) →* rootsOfUnity m ℂ :=
  (MilnorKTheory.steinbergSymbolEquiv ℂ (rootsOfUnity m ℂ)).symm
    ⟨complexHilbertNormSymbol m, isSteinbergSymbol_complexHilbertNormSymbol m⟩

/-- Explicit unfolding of `complexHilbertK2Hom`. -/
theorem complexHilbertK2Hom_def (m : ℕ) :
    complexHilbertK2Hom m =
      (MilnorKTheory.steinbergSymbolEquiv ℂ (rootsOfUnity m ℂ)).symm
        ⟨complexHilbertNormSymbol m, isSteinbergSymbol_complexHilbertNormSymbol m⟩ :=
  rfl

/-- `complexHilbertK2Hom m` is the trivial group homomorphism $1$. -/
theorem complexHilbertK2Hom_eq_one (m : ℕ) :
    complexHilbertK2Hom m = 1 := by
  apply (MilnorKTheory.steinbergSymbolEquiv ℂ (rootsOfUnity m ℂ)).injective
  rw [complexHilbertK2Hom_def, Equiv.apply_symm_apply]
  apply Subtype.ext
  funext u v
  rw [MilnorKTheory.steinbergSymbolEquiv_apply, MonoidHom.one_apply]
  rfl

/-- `complexHilbertK2Hom m` vanishes multiplicatively on every element of
$K_2^{\mathrm{M}}(\mathbb{C})$. -/
@[simp]
theorem complexHilbertK2Hom_apply (m : ℕ)
    (x : Multiplicative (MilnorKTheory.MilnorKGroup ℂ 2)) :
    complexHilbertK2Hom m x = 1 := by
  rw [complexHilbertK2Hom_eq_one, MonoidHom.one_apply]

/-- At $m = 2$, `complexHilbertNormSymbol 2` agrees with the sign-transported quadratic Hilbert
symbol `TauCeti.hilbertSymbol` on $\mathbb{C}^\times$. -/
theorem complexHilbertNormSymbol_two_eq_hilbertSymbol (a b : ℂˣ) :
    complexHilbertNormSymbol 2 a b =
      intUnitsEquivRootsOfUnityTwo ℂ (TauCeti.hilbertSymbol a b) := by
  rw [complexHilbertNormSymbol_apply, TauCeti.hilbertSymbol_eq_one_of_isAlgClosed, map_one]

/-- **Exact local nondegeneracy on $\mathbb{C}^\times$**: for every $m \ge 1$ and $a \in
\mathbb{C}^\times$, $(\forall b \in \mathbb{C}^\times,\ (a, b)_{m, \mathbb{C}} = 1) \iff
\exists c \in \mathbb{C}^\times,\ c^m = a$, with both sides holding universally on
$\mathbb{C}^\times$ while $|\mu_m(\mathbb{C})| = m$. -/
theorem forall_complexHilbertNormSymbol_eq_one_iff_exists_pow (m : ℕ) [NeZero m] (a : ℂˣ) :
    (∀ b : ℂˣ, complexHilbertNormSymbol m a b = 1) ↔ ∃ c : ℂˣ, c ^ m = a :=
  ⟨fun _ ↦ exists_pow_eq_complex_units m a, fun _ _ ↦ complexHilbertNormSymbol_apply m a _⟩

end ComplexArchimedean

/-! ### 4. Wild Dyadic Local Hilbert Norm Residue Symbol ($F_v = \mathbb{Q}_2$, $m = 2$) -/

section WildDyadic

/-- **Wild dyadic local Hilbert norm residue symbol** $(\cdot, \cdot)_2 :
\mathbb{Q}_2^\times \times \mathbb{Q}_2^\times \to \mu_2(\mathbb{Q}_2)$, transporting
`TauCeti.hilbertSymbol` on $\mathbb{Q}_2$ along `intUnitsEquivRootsOfUnityTwo ℚ_[2]`. -/
noncomputable def dyadicHilbertNormSymbol (a b : ℚ_[2]ˣ) : rootsOfUnity 2 ℚ_[2] :=
  intUnitsEquivRootsOfUnityTwo ℚ_[2] (TauCeti.hilbertSymbol a b)

/-- Explicit unfolding of `dyadicHilbertNormSymbol`. -/
theorem dyadicHilbertNormSymbol_def (a b : ℚ_[2]ˣ) :
    dyadicHilbertNormSymbol a b =
      intUnitsEquivRootsOfUnityTwo ℚ_[2] (TauCeti.hilbertSymbol a b) :=
  rfl

/-- Coercing `dyadicHilbertNormSymbol a b` to $\mathbb{Q}_2^\times$ equals the cast of
`TauCeti.hilbertSymbol a b`. -/
@[simp]
theorem coe_dyadicHilbertNormSymbol (a b : ℚ_[2]ˣ) :
    (dyadicHilbertNormSymbol a b : ℚ_[2]ˣ) =
      Units.map (Int.castRingHom ℚ_[2] : ℤ →* ℚ_[2]) (TauCeti.hilbertSymbol a b) :=
  rfl

/-- The canonical uniformizer unit $2 \in \mathbb{Q}_2^\times$. -/
noncomputable def padicTwoUnitTwo : ℚ_[2]ˣ :=
  Units.mk0 2 two_ne_zero

/-- Explicit unfolding of `padicTwoUnitTwo`. -/
theorem padicTwoUnitTwo_def : padicTwoUnitTwo = Units.mk0 (2 : ℚ_[2]) two_ne_zero :=
  rfl

/-- Coercion of `padicTwoUnitTwo` to $\mathbb{Q}_2$ equals $2$. -/
@[simp]
theorem val_padicTwoUnitTwo : ((padicTwoUnitTwo : ℚ_[2]ˣ) : ℚ_[2]) = 2 :=
  rfl

/-- The canonical odd dyadic unit $5 \in \mathbb{Q}_2^\times$. -/
noncomputable def padicTwoUnitFive : ℚ_[2]ˣ :=
  Units.mk0 (5 : ℕ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero 4))

/-- Explicit unfolding of `padicTwoUnitFive`. -/
theorem padicTwoUnitFive_def :
    padicTwoUnitFive = Units.mk0 ((5 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero 4)) :=
  rfl

/-- Coercion of `padicTwoUnitFive` to $\mathbb{Q}_2$ equals $5$. -/
@[simp]
theorem val_padicTwoUnitFive : ((padicTwoUnitFive : ℚ_[2]ˣ) : ℚ_[2]) = 5 := by
  rw [padicTwoUnitFive_def, Units.val_mk0]
  norm_num

/-- The canonical odd dyadic unit $7 \in \mathbb{Q}_2^\times$. -/
noncomputable def padicTwoUnitSeven : ℚ_[2]ˣ :=
  Units.mk0 (7 : ℕ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero 6))

/-- Explicit unfolding of `padicTwoUnitSeven`. -/
theorem padicTwoUnitSeven_def :
    padicTwoUnitSeven = Units.mk0 ((7 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero 6)) :=
  rfl

/-- Coercion of `padicTwoUnitSeven` to $\mathbb{Q}_2$ equals $7$. -/
@[simp]
theorem val_padicTwoUnitSeven : ((padicTwoUnitSeven : ℚ_[2]ˣ) : ℚ_[2]) = 7 := by
  rw [padicTwoUnitSeven_def, Units.val_mk0]
  norm_num

/-- **Serre's closed formula for `dyadicHilbertNormSymbol` in $\mu_2(\mathbb{Q}_2)$**: for
$a = 2^\alpha u$ and $b = 2^\beta v$ with $u, v \in \mathbb{Z}_2^\times$,
$(a, b)_2 = (-1)^{\varepsilon(u)\varepsilon(v) + \alpha \omega(v) + \beta \omega(u)}$. -/
theorem dyadicHilbertNormSymbol_eq_serre {a b : ℚ_[2]ˣ} {α β : ℤ} {u v : ℤ_[2]ˣ}
    (ha : (a : ℚ_[2]) = 2 ^ α * u) (hb : (b : ℚ_[2]) = 2 ^ β * v) :
    dyadicHilbertNormSymbol a b =
      TauCeti.negOneRootsOfUnity ^
        (TauCeti.serreEps u * TauCeti.serreEps v + (α : ZMod 2) * TauCeti.serreOmega v +
          (β : ZMod 2) * TauCeti.serreOmega u).val := by
  rw [dyadicHilbertNormSymbol_def, TauCeti.hilbertSymbol_padicTwo ha hb]
  set e : ZMod 2 :=
    TauCeti.serreEps u * TauCeti.serreEps v + (α : ZMod 2) * TauCeti.serreOmega v +
      (β : ZMod 2) * TauCeti.serreOmega u
  have he : (-1 : ℤˣ) ^ e = (-1 : ℤˣ) ^ e.val := by
    rw [← uzpow_natCast (R := ZMod 2), ZMod.natCast_zmod_val]
  rw [he, map_pow, intUnitsEquivRootsOfUnityTwo_neg_one]

/-- Over $\mathbb{Q}_2$, `TauCeti.hilbertSymbol` is a $\mathbb{Z}^\times$-valued Steinberg
symbol. -/
theorem isSteinbergSymbol_hilbertSymbol_padicTwo :
    TauCeti.IsSteinbergSymbol (TauCeti.hilbertSymbol (K := ℚ_[2])) :=
  TauCeti.isSteinbergSymbol_iff.mpr
    ⟨fun a₁ a₂ b ↦ TauCeti.hilbertSymbol_mul_left (two_ne_zero : (2 : ℚ_[2]) ≠ 0) b a₁ a₂,
      TauCeti.hilbertSymbol_mul_right (two_ne_zero : (2 : ℚ_[2]) ≠ 0),
      TauCeti.hilbertSymbol_one_sub⟩

/-- **Steinberg symbol theorem over $\mathbb{Q}_2$**: the wild dyadic Hilbert norm residue symbol
`dyadicHilbertNormSymbol` is a Steinberg symbol into $\mu_2(\mathbb{Q}_2)$. -/
theorem isSteinbergSymbol_dyadicHilbertNormSymbol :
    TauCeti.IsSteinbergSymbol dyadicHilbertNormSymbol :=
  isSteinbergSymbol_comp_monoidHom (intUnitsEquivRootsOfUnityTwo ℚ_[2]).toMonoidHom
    isSteinbergSymbol_hilbertSymbol_padicTwo

/-- Left multiplicativity of `dyadicHilbertNormSymbol`. -/
@[simp]
theorem dyadicHilbertNormSymbol_mul_left (a₁ a₂ b : ℚ_[2]ˣ) :
    dyadicHilbertNormSymbol (a₁ * a₂) b =
      dyadicHilbertNormSymbol a₁ b * dyadicHilbertNormSymbol a₂ b :=
  isSteinbergSymbol_dyadicHilbertNormSymbol.map_mul_left a₁ a₂ b

/-- Right multiplicativity of `dyadicHilbertNormSymbol`. -/
@[simp]
theorem dyadicHilbertNormSymbol_mul_right (a b₁ b₂ : ℚ_[2]ˣ) :
    dyadicHilbertNormSymbol a (b₁ * b₂) =
      dyadicHilbertNormSymbol a b₁ * dyadicHilbertNormSymbol a b₂ :=
  isSteinbergSymbol_dyadicHilbertNormSymbol.map_mul_right a b₁ b₂

/-- Symmetry of `dyadicHilbertNormSymbol`: $(a, b)_2 = (b, a)_2$. -/
theorem dyadicHilbertNormSymbol_comm (a b : ℚ_[2]ˣ) :
    dyadicHilbertNormSymbol a b = dyadicHilbertNormSymbol b a := by
  let _ : Invertible (2 : ℚ_[2]) := invertibleOfNonzero two_ne_zero
  rw [dyadicHilbertNormSymbol_def, dyadicHilbertNormSymbol_def, TauCeti.hilbertSymbol_comm]

/-- The Steinberg identity $(a, 1 - a)_2 = 1$ in $\mu_2(\mathbb{Q}_2)$ for $1 - a \neq 0$. -/
@[simp]
theorem dyadicHilbertNormSymbol_one_sub (a : ℚ_[2]ˣ) (h : (1 : ℚ_[2]) - a ≠ 0) :
    dyadicHilbertNormSymbol a (Units.mk0 (1 - a) h) = 1 :=
  isSteinbergSymbol_dyadicHilbertNormSymbol.map_steinberg a h

/-- The group homomorphism $\mathrm{Multiplicative}(K_2^{\mathrm{M}}(\mathbb{Q}_2)) \to_*
\mu_2(\mathbb{Q}_2)$ descended from `dyadicHilbertNormSymbol`. -/
noncomputable def dyadicHilbertK2Hom :
    Multiplicative (MilnorKTheory.MilnorKGroup ℚ_[2] 2) →* rootsOfUnity 2 ℚ_[2] :=
  (MilnorKTheory.steinbergSymbolEquiv ℚ_[2] (rootsOfUnity 2 ℚ_[2])).symm
    ⟨dyadicHilbertNormSymbol, isSteinbergSymbol_dyadicHilbertNormSymbol⟩

/-- Explicit unfolding of `dyadicHilbertK2Hom`. -/
theorem dyadicHilbertK2Hom_def :
    dyadicHilbertK2Hom =
      (MilnorKTheory.steinbergSymbolEquiv ℚ_[2] (rootsOfUnity 2 ℚ_[2])).symm
        ⟨dyadicHilbertNormSymbol, isSteinbergSymbol_dyadicHilbertNormSymbol⟩ :=
  rfl

/-- Evaluation of `dyadicHilbertK2Hom` on $\{a, b\} \in K_2^{\mathrm{M}}(\mathbb{Q}_2)$ yields
$(a, b)_2$. -/
@[simp]
theorem dyadicHilbertK2Hom_ofAdd_symbol₂ (a b : ℚ_[2]ˣ) :
    dyadicHilbertK2Hom (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) =
      dyadicHilbertNormSymbol a b :=
  MilnorKTheory.steinbergSymbolEquiv_symm_apply_symbol₂ ℚ_[2] (rootsOfUnity 2 ℚ_[2])
    ⟨dyadicHilbertNormSymbol, isSteinbergSymbol_dyadicHilbertNormSymbol⟩ a b

/-- Concrete dyadic evaluation $(-1, -1)_2 = -1$ in $\mu_2(\mathbb{Q}_2)$. -/
@[simp]
theorem dyadicHilbertNormSymbol_neg_one_neg_one :
    dyadicHilbertNormSymbol (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ) = TauCeti.negOneRootsOfUnity := by
  rw [dyadicHilbertNormSymbol_def, TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo,
    intUnitsEquivRootsOfUnityTwo_neg_one]

/-- Concrete dyadic evaluation $(-1, 2)_2 = 1$ in $\mu_2(\mathbb{Q}_2)$, witnessed by
$2 = 1^2 - (-1) \cdot 1^2$. -/
@[simp]
theorem dyadicHilbertNormSymbol_neg_one_two :
    dyadicHilbertNormSymbol (-1 : ℚ_[2]ˣ) padicTwoUnitTwo = 1 := by
  rw [dyadicHilbertNormSymbol_def, intUnitsEquivRootsOfUnityTwo_eq_one_iff,
    TauCeti.hilbertSymbol_eq_one_iff]
  refine ⟨1, 1, ?_⟩
  rw [val_padicTwoUnitTwo]
  norm_num

/-- Concrete dyadic evaluation $(-1, 5)_2 = 1$ in $\mu_2(\mathbb{Q}_2)$, witnessed by
$5 = 1^2 - (-1) \cdot 2^2$. -/
@[simp]
theorem dyadicHilbertNormSymbol_neg_one_five :
    dyadicHilbertNormSymbol (-1 : ℚ_[2]ˣ) padicTwoUnitFive = 1 := by
  rw [dyadicHilbertNormSymbol_def, intUnitsEquivRootsOfUnityTwo_eq_one_iff,
    TauCeti.hilbertSymbol_eq_one_iff]
  refine ⟨1, 2, ?_⟩
  rw [val_padicTwoUnitFive]
  norm_num

/-- Concrete dyadic evaluation $(2, 5)_2 = -1$ in $\mu_2(\mathbb{Q}_2)$. -/
@[simp]
theorem dyadicHilbertNormSymbol_two_five :
    dyadicHilbertNormSymbol padicTwoUnitTwo padicTwoUnitFive = TauCeti.negOneRootsOfUnity := by
  have h5 : padicTwoUnitFive = Units.mk0 (5 : ℚ_[2]) (by norm_num) := by
    apply Units.ext
    rw [val_padicTwoUnitFive, Units.val_mk0]
  rw [dyadicHilbertNormSymbol_def, padicTwoUnitTwo_def, h5, TauCeti.hilbertSymbol_two_five_padicTwo,
    intUnitsEquivRootsOfUnityTwo_neg_one]

/-- Concrete dyadic evaluation $(2, 7)_2 = 1$ in $\mu_2(\mathbb{Q}_2)$, witnessed by
$7 = 3^2 - 2 \cdot 1^2$. -/
@[simp]
theorem dyadicHilbertNormSymbol_two_seven :
    dyadicHilbertNormSymbol padicTwoUnitTwo padicTwoUnitSeven = 1 := by
  rw [dyadicHilbertNormSymbol_def, intUnitsEquivRootsOfUnityTwo_eq_one_iff,
    TauCeti.hilbertSymbol_eq_one_iff]
  refine ⟨3, 1, ?_⟩
  rw [val_padicTwoUnitTwo, val_padicTwoUnitSeven]
  norm_num

/-- **Surjectivity of the dyadic $K_2$ norm residue map**: `dyadicHilbertK2Hom` surjects onto
$\mu_2(\mathbb{Q}_2)$. -/
theorem dyadicHilbertK2Hom_surjective : Function.Surjective dyadicHilbertK2Hom := by
  intro ζ
  rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity ζ with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨Multiplicative.ofAdd (MilnorKTheory.symbol₂ (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)), ?_⟩
    rw [dyadicHilbertK2Hom_ofAdd_symbol₂, dyadicHilbertNormSymbol_neg_one_neg_one]

/-- The Milnor symbol $\{-1, -1\} \in K_2^{\mathrm{M}}(\mathbb{Q}_2)$ is nonzero. -/
theorem symbol₂_neg_one_ne_zero_padicTwo :
    MilnorKTheory.symbol₂ (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ) ≠ 0 := by
  intro h0
  have h1 : dyadicHilbertK2Hom
      (Multiplicative.ofAdd (MilnorKTheory.symbol₂ (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ))) = 1 := by
    rw [h0, ofAdd_zero, map_one]
  rw [dyadicHilbertK2Hom_ofAdd_symbol₂, dyadicHilbertNormSymbol_neg_one_neg_one] at h1
  exact TauCeti.negOneRootsOfUnity_ne_one (two_ne_zero : (2 : ℚ_[2]) ≠ 0) h1

/-- The dyadic square-class group $\mathbb{Q}_2^\times / (\mathbb{Q}_2^\times)^2$ has cardinality
$8$, represented bijectively by $\{1, -1, 5, -5, 2, -2, 10, -10\}$. -/
theorem natCard_squareClassGroup_padicTwo :
    Nat.card (TauCeti.SquareClassGroup ℚ_[2]) = 8 := by
  have heq := Nat.card_congr
    (Equiv.ofBijective _ TauCeti.squareClass_padicTwoSquareClassRep_bijective).symm
  rw [heq, Nat.card_fin]

/-- **Full local nondegeneracy on $\mathbb{Q}_2^\times$**: a dyadic unit $a \in \mathbb{Q}_2^\times$
pairs trivially with every $b \in \mathbb{Q}_2^\times$ under `dyadicHilbertNormSymbol` if and only
if $a$ is a square in $\mathbb{Q}_2^\times$. -/
theorem forall_dyadicHilbertNormSymbol_eq_one_iff_exists_sq (a : ℚ_[2]ˣ) :
    (∀ b : ℚ_[2]ˣ, dyadicHilbertNormSymbol a b = 1) ↔ ∃ c : ℚ_[2]ˣ, c ^ 2 = a := by
  let _ : Invertible (2 : ℚ_[2]) := invertibleOfNonzero two_ne_zero
  constructor
  · intro ha
    by_contra hnsq
    have hisq : ¬ IsSquare a := by
      rw [isSquare_iff_exists_sq]
      rintro ⟨c, rfl⟩
      exact hnsq ⟨c, rfl⟩
    obtain ⟨b, hb⟩ := TauCeti.exists_hilbertSymbol_eq_neg_one (two_ne_zero : (2 : ℚ_[2]) ≠ 0) hisq
    have h1 := ha b
    rw [dyadicHilbertNormSymbol_def, hb, intUnitsEquivRootsOfUnityTwo_neg_one] at h1
    exact TauCeti.negOneRootsOfUnity_ne_one (two_ne_zero : (2 : ℚ_[2]) ≠ 0) h1
  · rintro ⟨c, rfl⟩ b
    rw [dyadicHilbertNormSymbol_def, intUnitsEquivRootsOfUnityTwo_eq_one_iff]
    exact TauCeti.hilbertSymbol_eq_one_of_isSquare_left (IsSquare.sq c) b

/-- **Eight-representative dyadic nondegeneracy criterion**: $(a, b)_2 = 1$ holds for all eight
square-class representatives $b \in \{1, -1, 5, -5, 2, -2, 10, -10\}$ if and only if $a$ is a
square in $\mathbb{Q}_2^\times$. -/
theorem forall_padicTwoSquareClassRep_dyadicHilbertNormSymbol_eq_one_iff_exists_sq (a : ℚ_[2]ˣ) :
    (∀ i : Fin 8, dyadicHilbertNormSymbol a (TauCeti.padicTwoSquareClassRep i) = 1) ↔
      ∃ c : ℚ_[2]ˣ, c ^ 2 = a := by
  rw [← forall_dyadicHilbertNormSymbol_eq_one_iff_exists_sq]
  constructor
  · intro hrep b
    obtain ⟨i, hi⟩ := TauCeti.squareClass_padicTwoSquareClassRep_bijective.2
      (TauCeti.squareClass b)
    have hsq : TauCeti.hilbertSymbol a b =
        TauCeti.hilbertSymbol a (TauCeti.padicTwoSquareClassRep i) := by
      rw [← TauCeti.hilbertSymbolOnSquareClasses_squareClass a b, ← hi,
        TauCeti.hilbertSymbolOnSquareClasses_squareClass]
    rw [dyadicHilbertNormSymbol_def, hsq, ← dyadicHilbertNormSymbol_def]
    exact hrep i
  · intro ha i
    exact ha (TauCeti.padicTwoSquareClassRep i)

/-- **Three-generator dyadic nondegeneracy criterion**: because the classes of $-1$, $2$, and $5$
form an $\mathbb{F}_2$-basis of $\mathbb{Q}_2^\times / (\mathbb{Q}_2^\times)^2$
(`TauCeti.padicTwoSquareClassBasis`), $(a, -1)_2 = (a, 2)_2 = (a, 5)_2 = 1$ holds if and only if
$a$ is a square in $\mathbb{Q}_2^\times$. -/
theorem dyadicHilbertNormSymbol_generators_eq_one_iff_exists_sq (a : ℚ_[2]ˣ) :
    (dyadicHilbertNormSymbol a (-1) = 1 ∧
      dyadicHilbertNormSymbol a padicTwoUnitTwo = 1 ∧
      dyadicHilbertNormSymbol a padicTwoUnitFive = 1) ↔
      ∃ c : ℚ_[2]ˣ, c ^ 2 = a := by
  rw [← forall_dyadicHilbertNormSymbol_eq_one_iff_exists_sq]
  constructor
  · rintro ⟨hm1, h2, h5⟩ b
    have hsym_eq (y : ℚ_[2]ˣ) :
        TauCeti.hilbertSymbolOnSquareClasses (TauCeti.squareClass a) (TauCeti.squareClass y) =
          (intUnitsEquivRootsOfUnityTwo ℚ_[2]).symm (dyadicHilbertNormSymbol a y) := by
      rw [TauCeti.hilbertSymbolOnSquareClasses_squareClass, dyadicHilbertNormSymbol_def,
        MulEquiv.symm_apply_apply]
    have hbm1 : TauCeti.hilbertSymbolOnSquareClasses (TauCeti.squareClass a)
        (TauCeti.padicTwoSquareClassBasis 0) = 1 := by
      rw [TauCeti.coe_padicTwoSquareClassBasis, Matrix.cons_val_zero, hsym_eq (-1), hm1, map_one]
    have hb2 : TauCeti.hilbertSymbolOnSquareClasses (TauCeti.squareClass a)
        (TauCeti.padicTwoSquareClassBasis 1) = 1 := by
      rw [TauCeti.coe_padicTwoSquareClassBasis, Matrix.cons_val_one, Matrix.cons_val_zero,
        ← padicTwoUnitTwo_def, hsym_eq padicTwoUnitTwo, h2, map_one]
    have hb5 : TauCeti.hilbertSymbolOnSquareClasses (TauCeti.squareClass a)
        (TauCeti.padicTwoSquareClassBasis 2) = 1 := by
      have h5u : Units.mk0 (5 : ℚ_[2]) (by norm_num) = padicTwoUnitFive :=
        Units.ext (by rw [Units.val_mk0, val_padicTwoUnitFive])
      rw [TauCeti.coe_padicTwoSquareClassBasis, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, h5u, hsym_eq padicTwoUnitFive, h5, map_one]
    have hform (i : Fin 3) :
        TauCeti.hilbertSymbolForm ℚ_[2] (TauCeti.squareClass a)
          (TauCeti.padicTwoSquareClassBasis i) = 0 := by
      rw [TauCeti.hilbertSymbolForm_eq_zero_iff]
      fin_cases i
      · exact hbm1
      · exact hb2
      · exact hb5
    have hlin : TauCeti.hilbertSymbolForm ℚ_[2] (TauCeti.squareClass a) = 0 :=
      TauCeti.padicTwoSquareClassBasis.ext fun i ↦ hform i
    have hzb : TauCeti.hilbertSymbolForm ℚ_[2] (TauCeti.squareClass a)
        (TauCeti.squareClass b) = 0 := by
      rw [hlin, LinearMap.zero_apply]
    have hsb : TauCeti.hilbertSymbol a b = 1 := by
      rw [← TauCeti.hilbertSymbolOnSquareClasses_squareClass]
      exact (TauCeti.hilbertSymbolForm_eq_zero_iff _ _).mp hzb
    rw [dyadicHilbertNormSymbol_def, hsb, map_one]
  · intro ha
    exact ⟨ha (-1), ha padicTwoUnitTwo, ha padicTwoUnitFive⟩

end WildDyadic

end NumberTheory.KTheory.DyadicArchimedean
