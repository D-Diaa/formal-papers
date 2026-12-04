module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.Ring

/-!
# Deligne--Ribet and Serre $p$-Adic Pseudo-Measures and Iwasawa Series

This file develops the algebraic and $p$-adic group-ring formalism underlying
J.-P. Serre's $p$-adic zeta residue pseudo-measures and P. Deligne and
K. A. Ribet's Hilbert--Eisenstein $p$-adic pseudo-measures over totally real
number fields:

1. **Twisted group-algebra integration and smoothing elements**: for a
   commutative ring $R$ and abelian group $G$, `twistCharHom` and
   `twistedIntegral` evaluate $\int_G \varepsilon \cdot \mathcal{N}^k \, d\mu$
   on `MonoidAlgebra R G`, while `augSmoothElem` and `smoothElem` encode the
   smoothing elements $1 - \langle c \rangle$ and
   $1 - \mathcal{N}(c)\langle c \rangle$.
2. **Coherent Serre--Deligne--Ribet pseudo-measures and parity**: the pure-data
   structure `SerrePseudomeas` records the cyclotomic norm character, smoothed
   measures $\mu_c \in R[G]$, and complex-conjugation element $j \in G$;
   `IsCoherentPseudom` expresses Serre's cross-multiplication identity
   $(1 - \langle c \rangle)\mu_d = (1 - \langle d \rangle)\mu_c$ without
   denominators, and `IsTotallyEvenChar` together with `evenProjElem` captures
   totally even character doubling versus odd-character cancellation.
3. **Smoothed $L$-value uniqueness, pole annihilation, and Kummer congruences**:
   we establish cross-compatibility of smoothed integrals
   (`smoothed_integral_cross_mul`), uniqueness of interpolated negative-integer
   $L$-values independent of the auxiliary smoothing element $c$ over integral
   domains (`interpolated_lval_unique`), annihilation of the $s = 1$ ($k = 0$)
   trivial-character pole (`trivial_char_pole_annihilated`), and abstract as
   well as $p$-adic Kummer congruences (`deligne_ribet_kummer_congr`,
   `padic_kummer_shift_congr`).
4. **Canonical even-twist Iwasawa power series over $\mathbb{Z}_p$ and totally
   real fields**: `twistMeasure` and `iwasawaPowerSeries` map smoothed measures
   along $(1 + T)^{e(g)}$ into `PowerSeries ℤ_[p]` with exact constant-term
   specialization (`constantCoeff_iwasawaPowerSeries`,
   `constantCoeff_twisted_series`), and `deligne_ribet_even_twist_series`
   connects totally real number fields (`NumberField.IsTotallyReal`), odd
   primes $p \ge 3$, and positive even twists $2m \ge 2$, together with
   odd-character parity vanishing (`odd_char_evenProjElem_vanishes`).

## Main declarations

- `twistCharHom`, `twistedIntegral`, `augSmoothElem`, `smoothElem`: twisted
  character homomorphisms, group-algebra integration, and Deligne--Ribet
  smoothing elements with `@[scoped simp]` evaluation rules.
- `SerrePseudomeas`, `IsCoherentPseudom`, `IsTotallyEvenChar`, `evenProjElem`,
  `principalPseudom`: Serre pseudo-measure carrier, cross-multiplication
  coherence, parity predicates, and principal holomorphic pseudo-measures.
- `smoothed_integral_cross_mul`, `interpolated_lval_unique`,
  `trivial_char_pole_annihilated`, `deligne_ribet_kummer_congr`,
  `padic_kummer_shift_congr`: core interpolation, uniqueness, pole-annihilation,
  and Kummer congruence theorems.
- `twistMeasure`, `iwasawaPowerSeries`, `unitPadicNorm`,
  `totallyReal_archimedean_two_unit`, `deligne_ribet_even_twist_series`:
  Iwasawa power series over `ℤ_[p]` and totally real number field integration.
- `odd_char_evenProjElem_vanishes`: odd-character annihilation under even
  parity projection.

## References

- J.-P. Serre (1978), *Sur le résidu de la fonction zêta $p$-adique d'un corps
  de nombres*, C. R. Acad. Sci. Paris Sér. A--B 287, A183--A188, Thm. 1.
- P. Deligne and K. A. Ribet (1980), *Values of abelian $L$-functions at
  negative integers over totally real fields*, Invent. Math. 59, 227--286,
  Thm. 0.1, Thm. 0.5, and Thm. 8.2.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.DeligneRibetPseudom

/-! ### 1. Group-Algebra Measures, Twisted Integration, and Smoothing Factors -/

/-- Multiplicative character $g \mapsto \varepsilon(g)\mathcal{N}(g)^k$ into a
commutative ring $R$ associated with finite-order character `eps`, norm
character `normChar`, and nonnegative integer weight `k`. -/
def twistCharHom {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) : G →* R where
  toFun g := (eps g : R) * (normChar g : R) ^ k
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Units.val_mul, mul_pow]
    ring

/-- Pointwise evaluation of `twistCharHom` on a group element. -/
@[scoped simp]
theorem twistCharHom_apply {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) (g : G) :
    twistCharHom eps normChar k g = (eps g : R) * (normChar g : R) ^ k :=
  rfl

/-- Twisted group-algebra integration ring homomorphism
$\mu \mapsto \int_G \varepsilon \cdot \mathcal{N}^k \, d\mu$ on
`MonoidAlgebra R G`. -/
noncomputable def twistedIntegral {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) : MonoidAlgebra R G →+* R :=
  (MonoidAlgebra.lift R R G (twistCharHom eps normChar k)).toRingHom

/-- Integration of a Dirac point mass `MonoidAlgebra.single g r` against
$\varepsilon \cdot \mathcal{N}^k$. -/
@[scoped simp]
theorem twistedIntegral_single {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) (g : G) (r : R) :
    twistedIntegral eps normChar k (MonoidAlgebra.single g r) =
      r * ((eps g : R) * (normChar g : R) ^ k) := by
  change (MonoidAlgebra.lift R R G (twistCharHom eps normChar k))
    (MonoidAlgebra.single g r) = _
  rw [MonoidAlgebra.lift_single, twistCharHom_apply, smul_eq_mul]

/-- Augmentation smoothing element $1 - \langle c \rangle \in R[G]$ associated
with an auxiliary group element $c \in G$. -/
noncomputable def augSmoothElem {R G : Type*} [CommRing R] [CommGroup G]
    (c : G) : MonoidAlgebra R G :=
  1 - MonoidAlgebra.single c 1

/-- At the identity element $c = 1$, the augmentation smoothing element
$1 - \langle 1 \rangle$ vanishes. -/
@[scoped simp]
theorem augSmoothElem_one {R G : Type*} [CommRing R] [CommGroup G] :
    (augSmoothElem (1 : G) : MonoidAlgebra R G) = 0 := by
  change (1 : MonoidAlgebra R G) - MonoidAlgebra.single 1 1 = 0
  exact sub_self (1 : MonoidAlgebra R G)

/-- Twisted integral of the augmentation smoothing element $1 - \langle c \rangle$,
evaluating to the Euler-like factor $1 - \varepsilon(c)\mathcal{N}(c)^k$. -/
@[scoped simp]
theorem twistedIntegral_augSmoothElem {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) (c : G) :
    twistedIntegral eps normChar k (augSmoothElem c) =
      1 - (eps c : R) * (normChar c : R) ^ k := by
  unfold augSmoothElem
  rw [map_sub, map_one, twistedIntegral_single, one_mul]

/-- Norm-weighted Deligne--Ribet smoothing element
$1 - \mathcal{N}(c)\langle c \rangle \in R[G]$ at $c \in G$. -/
noncomputable def smoothElem {R G : Type*} [CommRing R] [CommGroup G]
    (normChar : G →* Rˣ) (c : G) : MonoidAlgebra R G :=
  1 - MonoidAlgebra.single c (normChar c : R)

/-- At $c = 1$, the norm-weighted smoothing element
$1 - \mathcal{N}(1)\langle 1 \rangle$ vanishes. -/
@[scoped simp]
theorem smoothElem_one {R G : Type*} [CommRing R] [CommGroup G]
    (normChar : G →* Rˣ) :
    smoothElem normChar (1 : G) = 0 := by
  unfold smoothElem
  rw [map_one, Units.val_one]
  exact sub_self (1 : MonoidAlgebra R G)

/-- Twisted integral of the norm-weighted smoothing element
$1 - \mathcal{N}(c)\langle c \rangle$, evaluating to
$1 - \varepsilon(c)\mathcal{N}(c)^{k + 1}$. -/
@[scoped simp]
theorem twistedIntegral_smoothElem {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) (c : G) :
    twistedIntegral eps normChar k (smoothElem normChar c) =
      1 - (eps c : R) * (normChar c : R) ^ (k + 1) := by
  unfold smoothElem
  rw [map_sub, map_one, twistedIntegral_single]
  ring

/-- Shift identity relating integration of `smoothElem` at weight $k$ to
integration of `augSmoothElem` at weight $k + 1$. -/
theorem twistedIntegral_smoothElem_succ {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) (c : G) :
    twistedIntegral eps normChar k (smoothElem normChar c) =
      twistedIntegral eps normChar (k + 1) (augSmoothElem c) := by
  rw [twistedIntegral_smoothElem, twistedIntegral_augSmoothElem]

/-! ### 2. Pure-Data Serre--Deligne--Ribet Pseudo-Measures and Parity -/

/-- Pure-data Serre--Deligne--Ribet pseudo-measure on a commutative group $G$
over a commutative ring $R$, storing the cyclotomic norm character, the family
of $c$-smoothed integral measures in $R[G]$, and the complex-conjugation parity
element in $G$. -/
structure SerrePseudomeas (R G : Type*) [CommRing R] [CommGroup G] where
  /-- Cyclotomic norm character $\mathcal{N} : G \to R^\times$. -/
  normChar : G →* Rˣ
  /-- Family of smoothed integral measures $c \mapsto \mu_c \in R[G]$. -/
  smoothed : G → MonoidAlgebra R G
  /-- Complex-conjugation parity element $j \in G$. -/
  involution : G

/-- Serre's denominator-free pseudo-measure coherence condition: $j^2 = 1$ in
$G$ and $(1 - \langle c \rangle)\mu_d = (1 - \langle d \rangle)\mu_c$ in $R[G]$
for all $c, d \in G$. -/
def IsCoherentPseudom {R G : Type*} [CommRing R] [CommGroup G]
    (lam : SerrePseudomeas R G) : Prop :=
  lam.involution * lam.involution = 1 ∧
    ∀ c d : G, augSmoothElem c * lam.smoothed d = augSmoothElem d * lam.smoothed c

/-- Predicate that a finite-order character $\varepsilon : G \to R^\times$ is
totally even with respect to the parity element $j \in G$, i.e.
$\varepsilon(j) = 1$. -/
def IsTotallyEvenChar {R G : Type*} [CommRing R] [CommGroup G]
    (j : G) (eps : G →* Rˣ) : Prop :=
  eps j = 1

/-- The trivial character $1 : G \to R^\times$ is totally even with respect to
every parity element $j \in G$. -/
theorem isTotallyEvenChar_one {R G : Type*} [CommRing R] [CommGroup G] (j : G) :
    IsTotallyEvenChar j (1 : G →* Rˣ) := by
  simp [IsTotallyEvenChar]

/-- Group-algebra unnormalized even projector $1 + \langle j \rangle \in R[G]$
associated with an element $j \in G$. -/
noncomputable def evenProjElem {R G : Type*} [CommRing R] [CommGroup G]
    (j : G) : MonoidAlgebra R G :=
  1 + MonoidAlgebra.single j 1

/-- Twisted integral of `evenProjElem j`, evaluating to
$1 + \varepsilon(j)\mathcal{N}(j)^k$. -/
@[scoped simp]
theorem twistedIntegral_evenProjElem {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) (j : G) :
    twistedIntegral eps normChar k (evenProjElem j) =
      1 + (eps j : R) * (normChar j : R) ^ k := by
  unfold evenProjElem
  rw [map_add, map_one, twistedIntegral_single, one_mul]

private theorem normChar_even_pow_eq_one {R G : Type*} [CommRing R] [CommGroup G]
    {lam : SerrePseudomeas R G} (hcoh : IsCoherentPseudom lam) (m : ℕ) :
    (lam.normChar lam.involution : R) ^ (2 * m) = 1 := by
  have hsq_units : lam.normChar lam.involution * lam.normChar lam.involution = 1 := by
    rw [← map_mul, hcoh.1, map_one]
  have hsq : (lam.normChar lam.involution : R) ^ 2 = 1 := by
    rw [sq, ← Units.val_mul, hsq_units, Units.val_one]
  rw [pow_mul, hsq, one_pow]

/-- Under `IsCoherentPseudom` and `IsTotallyEvenChar`, multiplying any measure
by `evenProjElem lam.involution` doubles its twisted integral at every even
weight $2m$. -/
theorem even_char_evenProjElem_integral {R G : Type*} [CommRing R] [CommGroup G]
    {lam : SerrePseudomeas R G} (hcoh : IsCoherentPseudom lam)
    {eps : G →* Rˣ} (heven : IsTotallyEvenChar lam.involution eps)
    (m : ℕ) (μ : MonoidAlgebra R G) :
    twistedIntegral eps lam.normChar (2 * m) (evenProjElem lam.involution * μ) =
      2 * twistedIntegral eps lam.normChar (2 * m) μ := by
  rw [map_mul, twistedIntegral_evenProjElem, heven, Units.val_one, one_mul,
    normChar_even_pow_eq_one hcoh m]
  ring

/-- Canonical holomorphic pseudo-measure generated by an integral measure
$\mu \in R[G]$ via $\mu_c = (1 - \langle c \rangle)\mu$. -/
noncomputable def principalPseudom {R G : Type*} [CommRing R] [CommGroup G]
    (normChar : G →* Rˣ) (μ : MonoidAlgebra R G) (j : G) :
    SerrePseudomeas R G where
  normChar := normChar
  smoothed c := augSmoothElem c * μ
  involution := j

/-- Every `principalPseudom` with an order-at-most-two parity element $j^2 = 1$
satisfies Serre's coherence condition `IsCoherentPseudom`. -/
theorem isCoherentPseudom_principal {R G : Type*} [CommRing R] [CommGroup G]
    (normChar : G →* Rˣ) (μ : MonoidAlgebra R G) {j : G} (hj : j * j = 1) :
    IsCoherentPseudom (principalPseudom normChar μ j) := by
  refine ⟨hj, ?_⟩
  intro c d
  dsimp [principalPseudom]
  ring

/-- Smoothed interpolation formula for `principalPseudom`: integrating the
$c$-smoothed measure recovers $(1 - \varepsilon(c)\mathcal{N}(c)^k)$ times the
integral of $\mu$. -/
theorem principalPseudom_interpolation {R G : Type*} [CommRing R] [CommGroup G]
    (normChar : G →* Rˣ) (μ : MonoidAlgebra R G) (j : G)
    (eps : G →* Rˣ) (k : ℕ) (c : G) :
    twistedIntegral eps normChar k ((principalPseudom normChar μ j).smoothed c) =
      (1 - (eps c : R) * (normChar c : R) ^ k) *
        twistedIntegral eps normChar k μ := by
  change twistedIntegral eps normChar k (augSmoothElem c * μ) = _
  rw [map_mul, twistedIntegral_augSmoothElem]

/-! ### 3. Smoothed $L$-Value Uniqueness, Pole Annihilation, and Kummer Congruences -/

/-- Serre--Deligne--Ribet cross-compatibility of smoothed integrals: for any
coherent pseudo-measure, the smoothed integrals at $c$ and $d$ cross-multiply by
their respective smoothing Euler factors $1 - \varepsilon(\cdot)\mathcal{N}(\cdot)^k$. -/
theorem smoothed_integral_cross_mul {R G : Type*} [CommRing R] [CommGroup G]
    {lam : SerrePseudomeas R G} (hcoh : IsCoherentPseudom lam)
    (eps : G →* Rˣ) (k : ℕ) (c d : G) :
    (1 - (eps c : R) * (lam.normChar c : R) ^ k) *
        twistedIntegral eps lam.normChar k (lam.smoothed d) =
      (1 - (eps d : R) * (lam.normChar d : R) ^ k) *
        twistedIntegral eps lam.normChar k (lam.smoothed c) := by
  have hrel :=
    congrArg (twistedIntegral eps lam.normChar k) (hcoh.2 c d)
  simpa only [map_mul, twistedIntegral_augSmoothElem] using hrel

/-- Uniqueness and auxiliary-element independence of interpolated negative-integer
$L$-values $L_{F,(p)}(1 - k, \varepsilon)$ over an integral domain $R$: whenever
the smoothing factors at $c$ and $d$ are both nonzero, any two values satisfying
the smoothed Deligne--Ribet interpolation formulas at $c$ and $d$ coincide. -/
theorem interpolated_lval_unique {R G : Type*} [CommRing R] [IsDomain R]
    [CommGroup G] {lam : SerrePseudomeas R G} (hcoh : IsCoherentPseudom lam)
    {eps : G →* Rˣ} {k : ℕ} {c d : G}
    (hc : 1 - (eps c : R) * (lam.normChar c : R) ^ k ≠ 0)
    (hd : 1 - (eps d : R) * (lam.normChar d : R) ^ k ≠ 0)
    {lVal₁ lVal₂ : R}
    (h₁ : twistedIntegral eps lam.normChar k (lam.smoothed c) =
      (1 - (eps c : R) * (lam.normChar c : R) ^ k) * lVal₁)
    (h₂ : twistedIntegral eps lam.normChar k (lam.smoothed d) =
      (1 - (eps d : R) * (lam.normChar d : R) ^ k) * lVal₂) :
    lVal₁ = lVal₂ := by
  have hcross := smoothed_integral_cross_mul hcoh eps k d c
  rw [h₁, h₂] at hcross
  have hprod :
      ((1 - (eps c : R) * (lam.normChar c : R) ^ k) *
        (1 - (eps d : R) * (lam.normChar d : R) ^ k)) * lVal₁ =
      ((1 - (eps c : R) * (lam.normChar c : R) ^ k) *
        (1 - (eps d : R) * (lam.normChar d : R) ^ k)) * lVal₂ := by
    linear_combination hcross
  exact mul_left_cancel₀ (mul_ne_zero hc hd) hprod

/-- Serre's $s = 1$ ($k = 0$) pole annihilation and $k \ge 1$ regularity: at the
trivial character $\varepsilon = 1$ and $k = 0$, the smoothing factor vanishes
identically, whereas whenever $\mathcal{N}(c)^k \neq 1$ the smoothing Euler
factor is nonzero. -/
theorem trivial_char_pole_annihilated {R G : Type*} [CommRing R] [CommGroup G]
    (lam : SerrePseudomeas R G) (c : G) {k : ℕ}
    (hc : (SerrePseudomeas.normChar lam c : R) ^ k ≠ 1) :
    twistedIntegral 1 (SerrePseudomeas.normChar lam) 0
        (augSmoothElem c : MonoidAlgebra R G) = 0 ∧
      twistedIntegral 1 (SerrePseudomeas.normChar lam) k
        (augSmoothElem c : MonoidAlgebra R G) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp
  · rw [twistedIntegral_augSmoothElem, MonoidHom.one_apply, Units.val_one, one_mul]
    exact sub_ne_zero.mpr hc.symm

/-- Abstract Deligne--Ribet Kummer congruences: if two character-weight pairs
$(\varepsilon_1, k_1)$ and $(\varepsilon_2, k_2)$ are pointwise congruent on $G$
modulo an ideal $I \subseteq R$, then their twisted integrals against every
integral measure $\mu \in R[G]$ are congruent modulo $I$. -/
theorem deligne_ribet_kummer_congr {R G : Type*} [CommRing R] [CommGroup G]
    (lam : SerrePseudomeas R G) (eps₁ eps₂ : G →* Rˣ) (k₁ k₂ : ℕ) (I : Ideal R)
    (hcongr : ∀ g : G,
      (eps₁ g : R) * (lam.normChar g : R) ^ k₁ -
        (eps₂ g : R) * (lam.normChar g : R) ^ k₂ ∈ I)
    (μ : MonoidAlgebra R G) :
    twistedIntegral eps₁ lam.normChar k₁ μ -
      twistedIntegral eps₂ lam.normChar k₂ μ ∈ I := by
  refine MonoidAlgebra.induction_on
    (motive := fun ν =>
      twistedIntegral eps₁ lam.normChar k₁ ν -
        twistedIntegral eps₂ lam.normChar k₂ ν ∈ I) μ ?_ ?_ ?_
  · intro g
    change twistedIntegral eps₁ lam.normChar k₁ (MonoidAlgebra.single g 1) -
      twistedIntegral eps₂ lam.normChar k₂ (MonoidAlgebra.single g 1) ∈ I
    simpa only [twistedIntegral_single, one_mul] using hcongr g
  · intro x y hx hy
    have hsum :
        twistedIntegral eps₁ lam.normChar k₁ (x + y) -
          twistedIntegral eps₂ lam.normChar k₂ (x + y) =
        (twistedIntegral eps₁ lam.normChar k₁ x -
          twistedIntegral eps₂ lam.normChar k₂ x) +
        (twistedIntegral eps₁ lam.normChar k₁ y -
          twistedIntegral eps₂ lam.normChar k₂ y) := by
      simp only [map_add]
      ring
    rw [hsum]
    exact I.add_mem hx hy
  · intro r x hx
    have hsmul₁ :
        twistedIntegral eps₁ lam.normChar k₁ (r • x) =
          r * twistedIntegral eps₁ lam.normChar k₁ x := by
      change (MonoidAlgebra.lift R R G (twistCharHom eps₁ lam.normChar k₁)) (r • x) = _
      rw [map_smul, smul_eq_mul]
      rfl
    have hsmul₂ :
        twistedIntegral eps₂ lam.normChar k₂ (r • x) =
          r * twistedIntegral eps₂ lam.normChar k₂ x := by
      change (MonoidAlgebra.lift R R G (twistCharHom eps₂ lam.normChar k₂)) (r • x) = _
      rw [map_smul, smul_eq_mul]
      rfl
    have hsub :
        twistedIntegral eps₁ lam.normChar k₁ (r • x) -
          twistedIntegral eps₂ lam.normChar k₂ (r • x) =
        r * (twistedIntegral eps₁ lam.normChar k₁ x -
          twistedIntegral eps₂ lam.normChar k₂ x) := by
      rw [hsmul₁, hsmul₂, mul_sub]
    rw [hsub]
    exact I.mul_mem_left r hx

/-- $p$-adic Kummer shift congruence modulo $p^n \mathbb{Z}_p$: whenever
$\mathcal{N}(g)^d - 1 \in p^n \mathbb{Z}_p$ for all $g \in G$ (e.g. for
$d = (p - 1)p^{n - 1}$), the twisted integrals at weights $k + d$ and $k$ are
congruent modulo `Ideal.span {(p : ℤ_[p]) ^ n}`. -/
theorem padic_kummer_shift_congr (p : ℕ) [Fact p.Prime] {G : Type*} [CommGroup G]
    (lam : SerrePseudomeas ℤ_[p] G) (eps : G →* (ℤ_[p])ˣ) (k d n : ℕ)
    (hpow : ∀ g : G,
      (lam.normChar g : ℤ_[p]) ^ d - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ n})
    (μ : MonoidAlgebra ℤ_[p] G) :
    twistedIntegral eps lam.normChar (k + d) μ -
      twistedIntegral eps lam.normChar k μ ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  refine deligne_ribet_kummer_congr lam eps eps (k + d) k
    (Ideal.span {(p : ℤ_[p]) ^ n}) ?_ μ
  intro g
  have hfac :
      (eps g : ℤ_[p]) * (lam.normChar g : ℤ_[p]) ^ (k + d) -
        (eps g : ℤ_[p]) * (lam.normChar g : ℤ_[p]) ^ k =
      ((eps g : ℤ_[p]) * (lam.normChar g : ℤ_[p]) ^ k) *
        ((lam.normChar g : ℤ_[p]) ^ d - 1) := by
    rw [pow_add]
    ring
  rw [hfac]
  exact (Ideal.span {(p : ℤ_[p]) ^ n}).mul_mem_left _ (hpow g)

/-! ### 4. Canonical Even-Twist Iwasawa Power Series over `ℤ_[p]` and Totally Real Fields -/

/-- Group-algebra Tate/Iwasawa twist endomorphism $\mathrm{Tw}_{\varepsilon \mathcal{N}^k}$
sending each basis element $[g]$ to $\varepsilon(g)\mathcal{N}(g)^k [g]$. -/
noncomputable def twistMeasure {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) :
    MonoidAlgebra R G →+* MonoidAlgebra R G :=
  (MonoidAlgebra.lift R (MonoidAlgebra R G) G
    { toFun := fun g =>
        MonoidAlgebra.single g ((eps g : R) * (normChar g : R) ^ k)
      map_one' := by
        simp only [map_one, Units.val_one, one_pow, mul_one]
        rfl
      map_mul' := fun g h => by
        rw [MonoidAlgebra.single_mul_single]
        congr 1
        simp only [map_mul, Units.val_mul, mul_pow]
        ring }).toRingHom

/-- Action of `twistMeasure` on a Dirac point mass `MonoidAlgebra.single g r`. -/
@[scoped simp]
theorem twistMeasure_single {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) (g : G) (r : R) :
    twistMeasure eps normChar k (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (r * ((eps g : R) * (normChar g : R) ^ k)) := by
  unfold twistMeasure
  change (MonoidAlgebra.lift R (MonoidAlgebra R G) G _)
    (MonoidAlgebra.single g r) = _
  rw [MonoidAlgebra.lift_single]
  change r • MonoidAlgebra.single g ((eps g : R) * (normChar g : R) ^ k) = _
  rw [MonoidAlgebra.smul_single, smul_eq_mul]

/-- Augmentation-integration of `twistMeasure eps normChar k μ` recovers the
twisted integral `twistedIntegral eps normChar k μ`. -/
theorem twistedIntegral_twistMeasure {R G : Type*} [CommRing R] [CommGroup G]
    (eps normChar : G →* Rˣ) (k : ℕ) (μ : MonoidAlgebra R G) :
    twistedIntegral 1 normChar 0 (twistMeasure eps normChar k μ) =
      twistedIntegral eps normChar k μ := by
  refine MonoidAlgebra.induction_on
    (motive := fun ν =>
      twistedIntegral 1 normChar 0 (twistMeasure eps normChar k ν) =
        twistedIntegral eps normChar k ν) μ ?_ ?_ ?_
  · intro g
    change twistedIntegral 1 normChar 0
      (twistMeasure eps normChar k (MonoidAlgebra.single g 1)) =
      twistedIntegral eps normChar k (MonoidAlgebra.single g 1)
    simp
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]
  · intro r x hx
    have hsmul_tw :
        twistMeasure eps normChar k (r • x) =
          r • twistMeasure eps normChar k x := by
      unfold twistMeasure
      exact map_smul (MonoidAlgebra.lift R (MonoidAlgebra R G) G _) r x
    have hsmul₀ : ∀ z : MonoidAlgebra R G,
        twistedIntegral 1 normChar 0 (r • z) =
          r * twistedIntegral 1 normChar 0 z := fun z => by
      change (MonoidAlgebra.lift R R G (twistCharHom 1 normChar 0)) (r • z) = _
      rw [map_smul, smul_eq_mul]
      rfl
    have hsmul_k :
        twistedIntegral eps normChar k (r • x) =
          r * twistedIntegral eps normChar k x := by
      change (MonoidAlgebra.lift R R G (twistCharHom eps normChar k)) (r • x) = _
      rw [map_smul, smul_eq_mul]
      rfl
    rw [hsmul_tw, hsmul₀, hsmul_k, hx]

/-- Canonical Mahler--Iwasawa formal power series additive homomorphism
associated with $\mathbb{Z}_p$-valued measures $\mu \in \mathbb{Z}_p[G]$ along
a discrete topological-generator exponent map `expOf : G → ℕ`, sending
$\sum_g c_g [g] \mapsto \sum_g c_g (1 + T)^{\mathrm{exp}(g)} \in \mathbb{Z}_p[[T]]$. -/
noncomputable def iwasawaPowerSeries (p : ℕ) [Fact p.Prime] {G : Type*}
    (expOf : G → ℕ) : MonoidAlgebra ℤ_[p] G →+ PowerSeries ℤ_[p] :=
  MonoidAlgebra.liftNC
    (PowerSeries.C : ℤ_[p] →+* PowerSeries ℤ_[p]).toAddMonoidHom
    (fun g => (1 + PowerSeries.X) ^ expOf g)

/-- Value of `iwasawaPowerSeries` on a Dirac point mass `MonoidAlgebra.single g r`. -/
@[scoped simp]
theorem iwasawaPowerSeries_single (p : ℕ) [Fact p.Prime] {G : Type*}
    (expOf : G → ℕ) (g : G) (r : ℤ_[p]) :
    iwasawaPowerSeries p expOf (MonoidAlgebra.single g r) =
      PowerSeries.C r * (1 + PowerSeries.X) ^ expOf g := by
  unfold iwasawaPowerSeries
  exact MonoidAlgebra.liftNC_single _ _ g r

private theorem iwasawaPowerSeries_smul (p : ℕ) [Fact p.Prime] {G : Type*}
    [CommGroup G] (expOf : G → ℕ) (r : ℤ_[p]) (μ : MonoidAlgebra ℤ_[p] G) :
    iwasawaPowerSeries p expOf (r • μ) =
      PowerSeries.C r * iwasawaPowerSeries p expOf μ := by
  refine MonoidAlgebra.induction_on
    (motive := fun ν =>
      ∀ a : ℤ_[p],
        iwasawaPowerSeries p expOf (a • ν) =
          PowerSeries.C a * iwasawaPowerSeries p expOf ν) μ ?_ ?_ ?_ r
  · intro g a
    change iwasawaPowerSeries p expOf (a • MonoidAlgebra.single g 1) =
      PowerSeries.C a * iwasawaPowerSeries p expOf (MonoidAlgebra.single g 1)
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      iwasawaPowerSeries_single, iwasawaPowerSeries_single, map_one, one_mul]
  · intro x y hx hy a
    rw [smul_add, map_add, map_add, hx a, hy a, mul_add]
  · intro s x hx a
    rw [smul_smul, hx (a * s), hx s, map_mul, mul_assoc]

/-- Evaluating the Iwasawa power series at $T = 0$ via `PowerSeries.constantCoeff`
recovers the $k = 0$ untwisted integral $\int_G 1 \, d\mu$. -/
theorem constantCoeff_iwasawaPowerSeries (p : ℕ) [Fact p.Prime] {G : Type*}
    [CommGroup G] (normChar : G →* (ℤ_[p])ˣ) (expOf : G → ℕ)
    (μ : MonoidAlgebra ℤ_[p] G) :
    (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p])
        (iwasawaPowerSeries p expOf μ) =
      twistedIntegral 1 normChar 0 μ := by
  refine MonoidAlgebra.induction_on
    (motive := fun ν =>
      (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p])
          (iwasawaPowerSeries p expOf ν) =
        twistedIntegral 1 normChar 0 ν) μ ?_ ?_ ?_
  · intro g
    change (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p])
        (iwasawaPowerSeries p expOf (MonoidAlgebra.single g 1)) =
      twistedIntegral 1 normChar 0 (MonoidAlgebra.single g 1)
    rw [iwasawaPowerSeries_single, map_mul, PowerSeries.constantCoeff_C, map_pow,
      map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
      add_zero, one_pow, mul_one, twistedIntegral_single, MonoidHom.one_apply,
      Units.val_one, pow_zero, mul_one, mul_one]
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]
  · intro r x hx
    have hsmul₀ :
        twistedIntegral 1 normChar 0 (r • x) =
          r * twistedIntegral 1 normChar 0 x := by
      change (MonoidAlgebra.lift ℤ_[p] ℤ_[p] G (twistCharHom 1 normChar 0))
        (r • x) = _
      rw [map_smul, smul_eq_mul]
      rfl
    rw [iwasawaPowerSeries_smul, map_mul, PowerSeries.constantCoeff_C,
      hsmul₀, hx]

/-- Specializing the twisted Iwasawa power series at $T = 0$ evaluates to the
Deligne--Ribet twisted integral $\int_G \varepsilon \cdot \mathcal{N}^k \, d\mu$. -/
theorem constantCoeff_twisted_series (p : ℕ) [Fact p.Prime] {G : Type*}
    [CommGroup G] (eps normChar : G →* (ℤ_[p])ˣ) (k : ℕ) (expOf : G → ℕ)
    (μ : MonoidAlgebra ℤ_[p] G) :
    (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p])
        (iwasawaPowerSeries p expOf (twistMeasure eps normChar k μ)) =
      twistedIntegral eps normChar k μ := by
  rw [constantCoeff_iwasawaPowerSeries p normChar expOf,
    twistedIntegral_twistMeasure]

/-- Global-unit $p$-adic norm homomorphism
$(\mathcal{O}_F)^\times \to \mathbb{Z}^\times \to \mathbb{Z}_p^\times$ attached
to the ring of integers `NumberField.RingOfIntegers F` of a field $F$. -/
noncomputable def unitPadicNorm (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] :
    (NumberField.RingOfIntegers F)ˣ →* (ℤ_[p])ˣ :=
  (Units.map (Int.castRingHom ℤ_[p]).toMonoidHom).comp
    (Units.map (Algebra.norm ℤ))

/-- On `ℚ` at $p = 3$, `unitPadicNorm` evaluates on $1 \in (\mathcal{O}_{\mathbb{Q}})^\times$
to $1 \in \mathbb{Z}_3^\times$. -/
@[scoped simp]
theorem unitPadicNorm_rat_three_one :
    unitPadicNorm ℚ 3 1 = 1 :=
  map_one (unitPadicNorm ℚ 3)

private theorem isUnit_two_padicInt {p : ℕ} [hp_prime : Fact p.Prime]
    (hp : 3 ≤ p) : IsUnit (2 : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  have hle : ‖(2 : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one 2
  have hnotlt : ¬ ‖(2 : ℤ_[p])‖ < 1 := by
    change ¬ ‖((2 : ℤ) : ℤ_[p])‖ < 1
    rw [PadicInt.norm_int_lt_one_iff_dvd]
    intro hdvd
    have hnat : p ∣ 2 := Int.ofNat_dvd.mp hdvd
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by omega) hnat
    omega
  exact le_antisymm hle (not_lt.mp hnotlt)

/-- Archimedean reality of algebraic integers in a totally real field together
with $p$-adic invertibility of $2 \in \mathbb{Z}_p^\times$ for every odd prime
$p \ge 3$ and evenness of positive twists $2m$. -/
theorem totallyReal_archimedean_two_unit
    (F : Type*) [Field F] [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (m : ℕ) (φ : F →+* ℂ)
    (α : NumberField.RingOfIntegers F) :
    Even (2 * m) ∧
      starRingEnd ℂ (φ (algebraMap (NumberField.RingOfIntegers F) F α)) =
        φ (algebraMap (NumberField.RingOfIntegers F) F α) ∧
      IsUnit (2 : ℤ_[p]) := by
  refine ⟨⟨m, by ring⟩, ?_, isUnit_two_padicInt hp⟩
  have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal φ
  rw [← hreal.coe_embedding_apply]
  exact Complex.conj_ofReal _

/-- Full Deligne--Ribet and Serre even-twist Iwasawa power series theorem over a
totally real number field $F$ (`[NumberField F] [NumberField.IsTotallyReal F]`)
for an odd prime $p \ge 3$ and positive even weight $2m \ge 2$ ($1 \le m$):
$F$ possesses a real infinite place, the canonical cyclotomic Euler factor
$1 - (1 + p)^{2m}$ is nonzero in $\mathbb{Z}_p$, twice the $T = 0$ constant
coefficient of the $2m$-twisted Iwasawa power series matches the
`evenProjElem`-projected smoothed integral, and smoothed integrals satisfy
cross-compatibility across all auxiliary elements $c, d \in G$. -/
theorem deligne_ribet_even_twist_series
    (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {G : Type*} [CommGroup G]
    (lam : SerrePseudomeas ℤ_[p] G) (hcoh : IsCoherentPseudom lam)
    (eps : G →* (ℤ_[p])ˣ) (heven : IsTotallyEvenChar lam.involution eps)
    (expOf : G → ℕ) {m : ℕ} (hm : 1 ≤ m) (c d : G) :
    (∃ v : NumberField.InfinitePlace F, v.IsReal) ∧
      (1 : ℤ_[p]) - (1 + (p : ℤ_[p])) ^ (2 * m) ≠ 0 ∧
      (2 : ℤ_[p]) *
          (PowerSeries.constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p])
            (iwasawaPowerSeries p expOf
              (twistMeasure eps lam.normChar (2 * m) (lam.smoothed c))) =
        twistedIntegral eps lam.normChar (2 * m)
          (evenProjElem lam.involution * lam.smoothed c) ∧
      (1 - (eps c : ℤ_[p]) * (lam.normChar c : ℤ_[p]) ^ (2 * m)) *
          twistedIntegral eps lam.normChar (2 * m) (lam.smoothed d) =
        (1 - (eps d : ℤ_[p]) * (lam.normChar d : ℤ_[p]) ^ (2 * m)) *
          twistedIntegral eps lam.normChar (2 * m) (lam.smoothed c) := by
  refine ⟨?_, ?_, ?_, smoothed_integral_cross_mul hcoh eps (2 * m) c d⟩
  · obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
    exact ⟨v, NumberField.IsTotallyReal.isReal v⟩
  · refine sub_ne_zero.mpr (Ne.symm ?_)
    have hgt : 1 < (1 + p) ^ (2 * m) :=
      Nat.one_lt_pow (by omega) (by omega)
    intro heq
    have hcast : (((1 + p) ^ (2 * m) : ℕ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using heq
    have hnat : (1 + p) ^ (2 * m) = 1 := Nat.cast_injective hcast
    omega
  · rw [constantCoeff_twisted_series,
      even_char_evenProjElem_integral hcoh heven m (lam.smoothed c)]

/-! ### 5. Odd-Character Parity Vanishing -/

/-- Odd-character vanishing contrast: whenever $\varepsilon(j) = -1$ on a
coherent pseudo-measure, `evenProjElem lam.involution` annihilates the twisted
integral at every even weight $2m$ (matching the trivial functional-equation
zeros of odd characters at negative odd integers $1 - 2m$). -/
theorem odd_char_evenProjElem_vanishes {R G : Type*} [CommRing R] [CommGroup G]
    {lam : SerrePseudomeas R G} (hcoh : IsCoherentPseudom lam)
    {eps : G →* Rˣ} (hodd : (eps lam.involution : R) = -1)
    (m : ℕ) (μ : MonoidAlgebra R G) :
    twistedIntegral eps lam.normChar (2 * m) (evenProjElem lam.involution * μ) =
      0 := by
  rw [map_mul, twistedIntegral_evenProjElem, hodd,
    normChar_even_pow_eq_one hcoh m]
  ring

end NumberTheory.IwasawaTheory.DeligneRibetPseudom

end
