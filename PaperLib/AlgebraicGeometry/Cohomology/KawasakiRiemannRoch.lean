module

public import PaperLib.AlgebraicGeometry.Stack.AlgebraicStack
public import PaperLib.AlgebraicGeometry.Stack.Inertia
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

import Mathlib.LinearAlgebra.Trace
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic

/-!
# Kawasaki Twisted Chern Character, Reid Cyclic Quotient Formula, and Stack Vector Bundles

This module formalizes the delocalized twisted Chern character $\mathrm{ch}_g(E)$, normal Koszul
Euler denominators and orbifold Todd classes $\mathrm{Td}_g(\mathcal{X})$, the Reid–Fletcher
isolated cyclic quotient Riemann–Roch formula with its exact cyclotomic Dedekind–Fourier identity,
vector bundles on scheme stacks (`StackVectorBundle`), equivariant inertia traces
(`stackInertiaTrace`), smooth proper Deligne–Mumford stacks over $\mathrm{Spec}\,K$
(`IsSmoothProperDMStackOver`), and hypothesis-sharpness results on $\mathbb{P}(1, 2)$:

1. **Delocalized twisted Chern character and orbifold Todd class**:
   `EigenbundleDecomposition` (`zero`, `unit`, `single`, `directSum`, `tensor`),
   `kawasakiTwistedChern` (`@[simp]` unital, additive, and multiplicative laws),
   `koszulNormalEuler`, `koszulNormalInv` (proving exact nilpotent-perturbation invertibility for
   $\mu \ne 0, \mu \ne 1$), `kawasakiOrbifoldTodd`, and `kawasakiTwistedChernTodd`.
2. **Inertia Chern ring homomorphism and Reid–Fletcher cyclic quotient formula**:
   `inertiaChernRingHom`, `isolatedCyclicRRContribution`, `cyclicKawasakiPolarizedRR`, and
   `reid_orbifold_rr_cyclic` proving tensor multiplicativity of $\mathrm{ch}_g$, ring-homomorphism
   laws of $\widetilde{\mathrm{ch}}$, non-vanishing of coprime cyclic Koszul denominators, and the
   exact cyclotomic Dedekind–Fourier identity
   $$\frac{1}{r} \sum_{j = 1}^{r - 1} \frac{\zeta^{j b}}{1 - (\zeta^j)^{-1}} =
     \frac{r - 1}{2 r} - \frac{b \bmod r}{r}$$
   for every $r \ge 2$, primitive $r$-th root $\zeta \in \mathbb{C}$, and $b \in \mathbb{N}$.
3. **Stack vector bundles and smooth proper Deligne–Mumford stacks over $\mathrm{Spec}\,K$**:
   `StackVectorBundle` (`trivial`, `free`, `tensor`, `pullback`, `ofCoarse`), `stackInertiaTrace`
   (with `stackInertiaTrace_idSection` matching the fiber rank on the identity section), and
   `IsSmoothProperDMStackOver` (proved under standard Lean axioms on every nonempty smooth proper
   $K$-scheme via `isSmoothProperDMStackOver_discrete_yoneda`).
4. **Sharpness results on $\mathbb{P}(1, 2)$ and normal Koszul units**:
   `not_int_kawasaki_untwisted_weighted_p12` (showing omission of the $g = -1$ twisted sector never
   yields an integer) and `not_isUnit_koszulNormalEuler_one` (necessity of $\mu \ne 1$).

## Main definitions

* `PaperLib.AlgebraicGeometry.Cohomology.EigenbundleDecomposition`,
  `PaperLib.AlgebraicGeometry.Cohomology.kawasakiTwistedChern`,
  `PaperLib.AlgebraicGeometry.Cohomology.koszulNormalEuler`,
  `PaperLib.AlgebraicGeometry.Cohomology.koszulNormalInv`,
  `PaperLib.AlgebraicGeometry.Cohomology.kawasakiOrbifoldTodd`,
  `PaperLib.AlgebraicGeometry.Cohomology.kawasakiTwistedChernTodd`.
* `PaperLib.AlgebraicGeometry.Cohomology.inertiaChernRingHom`,
  `PaperLib.AlgebraicGeometry.Cohomology.isolatedCyclicRRContribution`,
  `PaperLib.AlgebraicGeometry.Cohomology.cyclicKawasakiPolarizedRR`.
* `PaperLib.AlgebraicGeometry.Cohomology.StackVectorBundle`,
  `PaperLib.AlgebraicGeometry.Cohomology.stackInertiaTrace`,
  `PaperLib.AlgebraicGeometry.Cohomology.IsSmoothProperDMStackOver`.

## Main results

* `PaperLib.AlgebraicGeometry.Cohomology.koszulNormalEuler_mul_inv`,
  `PaperLib.AlgebraicGeometry.Cohomology.isUnit_koszulNormalEuler`,
  `PaperLib.AlgebraicGeometry.Cohomology.kawasakiTwistedChernTodd_isolated`.
* `PaperLib.AlgebraicGeometry.Cohomology.cyclic_dedekind_fourier_sum`,
  `PaperLib.AlgebraicGeometry.Cohomology.reid_orbifold_rr_cyclic`.
* `PaperLib.AlgebraicGeometry.Cohomology.stackInertiaTrace_idSection`,
  `PaperLib.AlgebraicGeometry.Cohomology.isSmoothProperDMStackOver_discrete_yoneda`.
* `PaperLib.AlgebraicGeometry.Cohomology.not_int_kawasaki_untwisted_weighted_p12`,
  `PaperLib.AlgebraicGeometry.Cohomology.not_isUnit_koszulNormalEuler_one`.

## References

* T. Kawasaki, *The Riemann–Roch theorem for complex V-manifolds*, Osaka J. Math. 16 (1979),
  151–159.
* M. Reid, *Young person's guide to canonical singularities*, Proc. Sympos. Pure Math. 46 (1987),
  345–414.
* A. Adem, J. Leida, and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge University Press
  (2007).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

namespace PaperLib.AlgebraicGeometry.Cohomology

open _root_.AlgebraicGeometry
open scoped PaperLib.CategoryTheory.Pseudofunctor

universe u v w

/-! ### 1. Delocalized Twisted Chern Character and Orbifold Todd Class -/

section TwistedChernTodd

/-- Finite $g$-eigenbundle decomposition
$E|_{\mathcal{X}_{(g)}} = \bigoplus_{i \in I} E_{g, \lambda_i}$ of an orbifold vector bundle on a
twisted sector $\mathcal{X}_{(g)}$, recording the eigenvalue $\lambda_i \in C$ and the untwisted
Chern character $\mathrm{ch}(E_{g, \lambda_i}) \in A$ of each summand. -/
structure EigenbundleDecomposition (C : Type u) [CommSemiring C]
    (A : Type v) [CommSemiring A] [Algebra C A] where
  /-- Finite index type of eigenbundle summands. -/
  Idx : Type w
  /-- Finiteness of the eigenbundle summand index type. -/
  [fintypeIdx : Fintype Idx]
  /-- Stabilizer eigenvalue $\lambda_i \in C$ on the $i$-th eigenbundle summand. -/
  eigenvalue : Idx → C
  /-- Untwisted sector Chern character $\mathrm{ch}(E_{g, \lambda_i}) \in A$ of the $i$-th
  summand. -/
  chern : Idx → A

attribute [instance] EigenbundleDecomposition.fintypeIdx

namespace EigenbundleDecomposition

variable (C : Type u) [CommSemiring C] (A : Type v) [CommSemiring A] [Algebra C A]

/-- Zero eigenbundle decomposition (empty direct sum). -/
@[expose]
def zero : EigenbundleDecomposition.{u, v, w} C A where
  Idx := PEmpty.{w + 1}
  eigenvalue := PEmpty.elim
  chern := PEmpty.elim

/-- Trivial rank-$1$ untwisted line bundle decomposition ($\lambda = 1$, $\mathrm{ch} = 1$). -/
@[expose]
def unit : EigenbundleDecomposition.{u, v, w} C A where
  Idx := PUnit.{w + 1}
  eigenvalue _ := 1
  chern _ := 1

instance instInhabited : Inhabited (EigenbundleDecomposition.{u, v, w} C A) :=
  ⟨unit C A⟩

variable {C A}

/-- Single eigenbundle summand with eigenvalue $\lambda \in C$ and Chern character $c \in A$. -/
@[expose]
def single (μ : C) (c : A) : EigenbundleDecomposition.{u, v, w} C A where
  Idx := PUnit.{w + 1}
  eigenvalue _ := μ
  chern _ := c

/-- Direct sum $E_1 \oplus E_2$ of $g$-eigenbundle decompositions. -/
@[expose]
def directSum (E₁ E₂ : EigenbundleDecomposition.{u, v, w} C A) :
    EigenbundleDecomposition.{u, v, w} C A where
  Idx := E₁.Idx ⊕ E₂.Idx
  eigenvalue := Sum.elim E₁.eigenvalue E₂.eigenvalue
  chern := Sum.elim E₁.chern E₂.chern

/-- Tensor product $E_1 \otimes E_2$ of $g$-eigenbundle decompositions: $g$ acts on
$E_{1, i} \otimes E_{2, j}$ by $\lambda_{1, i} \lambda_{2, j}$ with Chern character
$\mathrm{ch}(E_{1, i}) \cdot \mathrm{ch}(E_{2, j})$. -/
@[expose]
def tensor (E₁ E₂ : EigenbundleDecomposition.{u, v, w} C A) :
    EigenbundleDecomposition.{u, v, w} C A where
  Idx := E₁.Idx × E₂.Idx
  eigenvalue p := E₁.eigenvalue p.1 * E₂.eigenvalue p.2
  chern p := E₁.chern p.1 * E₂.chern p.2

end EigenbundleDecomposition

/-- **Kawasaki delocalized twisted Chern character**
$$\mathrm{ch}_g(E) = \sum_{i \in I} \lambda_i \, \mathrm{ch}(E_{g, \lambda_i}) \in A.$$ -/
@[expose]
def kawasakiTwistedChern {C : Type u} [CommSemiring C] {A : Type v} [CommSemiring A] [Algebra C A]
    (E : EigenbundleDecomposition.{u, v, w} C A) : A :=
  ∑ i : E.Idx, algebraMap C A (E.eigenvalue i) * E.chern i

/-- `kawasakiTwistedChern` of the zero bundle vanishes. -/
@[simp, grind =]
theorem kawasakiTwistedChern_zero (C : Type u) [CommSemiring C]
    (A : Type v) [CommSemiring A] [Algebra C A] :
    kawasakiTwistedChern (EigenbundleDecomposition.zero.{u, v, w} C A) = 0 := by
  unfold kawasakiTwistedChern EigenbundleDecomposition.zero
  dsimp only []
  exact Finset.sum_eq_zero fun i _ ↦ PEmpty.elim i

/-- `kawasakiTwistedChern` of the trivial rank-$1$ bundle equals $1$. -/
@[simp, grind =]
theorem kawasakiTwistedChern_unit (C : Type u) [CommSemiring C]
    (A : Type v) [CommSemiring A] [Algebra C A] :
    kawasakiTwistedChern (EigenbundleDecomposition.unit.{u, v, w} C A) = 1 := by
  unfold kawasakiTwistedChern EigenbundleDecomposition.unit
  dsimp only []
  rw [Finset.univ_unique, Finset.sum_singleton, map_one, one_mul]

/-- `kawasakiTwistedChern` of a single eigenbundle summand $(\mu, c)$ equals $\mu \cdot c$. -/
@[simp, grind =]
theorem kawasakiTwistedChern_single {C : Type u} [CommSemiring C]
    {A : Type v} [CommSemiring A] [Algebra C A] (μ : C) (c : A) :
    kawasakiTwistedChern (EigenbundleDecomposition.single.{u, v, w} μ c) =
      algebraMap C A μ * c := by
  unfold kawasakiTwistedChern EigenbundleDecomposition.single
  dsimp only []
  rw [Finset.univ_unique, Finset.sum_singleton]

/-- Additivity of `kawasakiTwistedChern` on direct sums $E_1 \oplus E_2$. -/
@[simp, grind =]
theorem kawasakiTwistedChern_directSum {C : Type u} [CommSemiring C]
    {A : Type v} [CommSemiring A] [Algebra C A]
    (E₁ E₂ : EigenbundleDecomposition.{u, v, w} C A) :
    kawasakiTwistedChern (E₁.directSum E₂) =
      kawasakiTwistedChern E₁ + kawasakiTwistedChern E₂ := by
  unfold kawasakiTwistedChern EigenbundleDecomposition.directSum
  dsimp only []
  rw [Fintype.sum_sum_type]
  rfl

/-- Multiplicativity of `kawasakiTwistedChern` on tensor products $E_1 \otimes E_2$. -/
@[simp, grind =]
theorem kawasakiTwistedChern_tensor {C : Type u} [CommSemiring C]
    {A : Type v} [CommSemiring A] [Algebra C A]
    (E₁ E₂ : EigenbundleDecomposition.{u, v, w} C A) :
    kawasakiTwistedChern (E₁.tensor E₂) =
      kawasakiTwistedChern E₁ * kawasakiTwistedChern E₂ := by
  unfold kawasakiTwistedChern EigenbundleDecomposition.tensor
  dsimp only []
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  ring

/-- Normal Koszul Euler factor $\mathrm{ch}(\Lambda^\bullet_{-\mu^{-1}} L^\vee) =
1 - \mu^{-1}(1 + \delta) \in A$ of a normal line eigenbundle $L$ with eigenvalue $\mu \in C$ and
nilpotent positive-degree Chern perturbation $\mathrm{ch}(L^\vee) = 1 + \delta$. -/
@[expose]
def koszulNormalEuler {C : Type u} [Field C] {A : Type v} [CommRing A] [Algebra C A]
    (μ : C) (δ : A) : A :=
  1 - algebraMap C A μ⁻¹ * (1 + δ)

/-- Truncated geometric-series inverse
$$\left(1 - \mu^{-1}(1 + \delta)\right)^{-1} =
  \frac{\mu}{\mu - 1} \sum_{m = 0}^{N} \left(\frac{\delta}{\mu - 1}\right)^m \in A$$
of `koszulNormalEuler μ δ` when $\mu \ne 0$, $\mu \ne 1$, and $\delta^{N + 1} = 0$. -/
@[expose]
def koszulNormalInv {C : Type u} [Field C] {A : Type v} [CommRing A] [Algebra C A]
    (μ : C) (δ : A) (N : ℕ) : A :=
  algebraMap C A (μ / (μ - 1)) *
    ∑ m ∈ Finset.range (N + 1), (algebraMap C A (μ - 1)⁻¹ * δ) ^ m

/-- Exact inverse identity `koszulNormalEuler μ δ * koszulNormalInv μ δ N = 1` for every non-zero,
non-identity eigenvalue $\mu \ne 0, 1$ and nilpotent class $\delta^{N + 1} = 0$. -/
theorem koszulNormalEuler_mul_inv {C : Type u} [Field C] {A : Type v} [CommRing A] [Algebra C A]
    {μ : C} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) {δ : A} {N : ℕ} (hδ : δ ^ (N + 1) = 0) :
    koszulNormalEuler μ δ * koszulNormalInv μ δ N = 1 := by
  have hsub : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have hscalar : (1 - algebraMap C A μ⁻¹) * algebraMap C A (μ / (μ - 1)) = 1 := by
    rw [← map_one (algebraMap C A), ← map_sub, ← map_mul]
    have hc : (1 - μ⁻¹) * (μ / (μ - 1)) = 1 := by field_simp [hμ0, hsub]
    rw [hc, map_one]
  have hcoeff : algebraMap C A μ⁻¹ * algebraMap C A (μ / (μ - 1)) =
      algebraMap C A (μ - 1)⁻¹ := by
    rw [← map_mul]
    congr 1
    field_simp [hμ0, hsub]
  let x : A := algebraMap C A (μ - 1)⁻¹ * δ
  have hx_nilp : x ^ (N + 1) = 0 := by
    dsimp [x]
    rw [mul_pow, hδ, mul_zero]
  have hprod : koszulNormalEuler μ δ * algebraMap C A (μ / (μ - 1)) = 1 - x := by
    unfold koszulNormalEuler
    calc
      (1 - algebraMap C A μ⁻¹ * (1 + δ)) * algebraMap C A (μ / (μ - 1))
        = (1 - algebraMap C A μ⁻¹) * algebraMap C A (μ / (μ - 1)) -
            (algebraMap C A μ⁻¹ * algebraMap C A (μ / (μ - 1))) * δ := by ring
      _ = 1 - x := by rw [hscalar, hcoeff]
  unfold koszulNormalInv
  calc
    koszulNormalEuler μ δ *
        (algebraMap C A (μ / (μ - 1)) * ∑ m ∈ Finset.range (N + 1), x ^ m)
      = (koszulNormalEuler μ δ * algebraMap C A (μ / (μ - 1))) *
          ∑ m ∈ Finset.range (N + 1), x ^ m := by ring
    _ = (1 - x) * ∑ m ∈ Finset.range (N + 1), x ^ m := by rw [hprod]
    _ = -((∑ m ∈ Finset.range (N + 1), x ^ m) * (x - 1)) := by ring
    _ = -(x ^ (N + 1) - 1) := by rw [geom_sum_mul]
    _ = 1 - x ^ (N + 1) := by ring
    _ = 1 := by rw [hx_nilp, sub_zero]

/-- Wait-free unit certificate: `koszulNormalEuler μ δ` is a unit in `A` whenever $\mu \ne 0$,
$\mu \ne 1$, and $\delta^{N + 1} = 0$. -/
theorem isUnit_koszulNormalEuler {C : Type u} [Field C] {A : Type v} [CommRing A] [Algebra C A]
    {μ : C} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) {δ : A} {N : ℕ} (hδ : δ ^ (N + 1) = 0) :
    IsUnit (koszulNormalEuler μ δ) :=
  IsUnit.of_mul_eq_one (koszulNormalInv μ δ N) (koszulNormalEuler_mul_inv hμ0 hμ1 hδ)

/-- **Kawasaki orbifold Todd class**
$$\mathrm{Td}_g(\mathcal{X}) = \mathrm{Td}(T\mathcal{X}_{(g)}) \cdot
  \prod_{i = 1}^{k} \mathrm{ch}\bigl(\Lambda^\bullet_{-\mu_i^{-1}} N_{g, \mu_i}^\vee\bigr)^{-1}$$
on a twisted sector with untwisted tangent Todd class `tdSector` and split normal eigenbundles
$(\mu_i, \delta_i)$. -/
@[expose]
def kawasakiOrbifoldTodd {C : Type u} [Field C] {A : Type v} [CommRing A] [Algebra C A]
    (tdSector : A) {k : ℕ} (μ : Fin k → C) (δ : Fin k → A) (N : ℕ) : A :=
  tdSector * ∏ i : Fin k, koszulNormalInv (μ i) (δ i) N

/-- On the untwisted sector ($k = 0$ normal eigenbundles), `kawasakiOrbifoldTodd` equals the
classical tangent Todd class `tdSector`. -/
@[simp, grind =]
theorem kawasakiOrbifoldTodd_empty {C : Type u} [Field C] {A : Type v} [CommRing A] [Algebra C A]
    (tdSector : A) (μ : Fin 0 → C) (δ : Fin 0 → A) (N : ℕ) :
    kawasakiOrbifoldTodd tdSector μ δ N = tdSector := by
  simp [kawasakiOrbifoldTodd]

/-- **Kawasaki twisted Chern–Todd integrand** $\mathrm{ch}_g(E) \cdot \mathrm{Td}_g(\mathcal{X})
\in A$ on a twisted sector $\mathcal{X}_{(g)}$. -/
@[expose]
def kawasakiTwistedChernTodd {C : Type u} [Field C] {A : Type v} [CommRing A] [Algebra C A]
    (E : EigenbundleDecomposition.{u, v, w} C A) (tdSector : A)
    {k : ℕ} (μ : Fin k → C) (δ : Fin k → A) (N : ℕ) : A :=
  kawasakiTwistedChern E * kawasakiOrbifoldTodd tdSector μ δ N

/-- Unfolding formula for `kawasakiTwistedChernTodd`. -/
theorem kawasakiTwistedChernTodd_def {C : Type u} [Field C] {A : Type v} [CommRing A] [Algebra C A]
    (E : EigenbundleDecomposition.{u, v, w} C A) (tdSector : A)
    {k : ℕ} (μ : Fin k → C) (δ : Fin k → A) (N : ℕ) :
    kawasakiTwistedChernTodd E tdSector μ δ N =
      kawasakiTwistedChern E * kawasakiOrbifoldTodd tdSector μ δ N := rfl

/-- Over an isolated fixed point ($\mathrm{Td}(T\mathcal{X}_{(g)}) = 1$, $\delta_i = 0$, non-zero
eigenvalues $\mu_i \ne 0, 1$), `kawasakiTwistedChernTodd` for a line bundle of eigenvalue $\mu_0$
reduces to $\mu_0 \cdot \prod_{i=1}^k (1 - \mu_i^{-1})^{-1}$. -/
theorem kawasakiTwistedChernTodd_isolated {C : Type u} [Field C]
    (μ₀ : C) {k : ℕ} (μ : Fin k → C) (hμ0 : ∀ i, μ i ≠ 0) (hμ1 : ∀ i, μ i ≠ 1) :
    kawasakiTwistedChernTodd (EigenbundleDecomposition.single.{u, u, w} μ₀ (1 : C))
      (1 : C) μ (fun _ ↦ (0 : C)) 0 =
      μ₀ * ∏ i : Fin k, (1 - (μ i)⁻¹)⁻¹ := by
  simp only [kawasakiTwistedChernTodd_def, kawasakiTwistedChern_single, Algebra.algebraMap_self,
    RingHom.id_apply, mul_one, kawasakiOrbifoldTodd, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold koszulNormalInv
  have hsum : (∑ m ∈ Finset.range (0 + 1), (algebraMap C C (μ i - 1)⁻¹ * (0 : C)) ^ m) = 1 := by
    simp
  rw [hsum, mul_one, Algebra.algebraMap_self, RingHom.id_apply]
  have hsub : μ i - 1 ≠ 0 := sub_ne_zero.mpr (hμ1 i)
  have h0 := hμ0 i
  field_simp [h0, hsub]

end TwistedChernTodd

/-! ### 2. Inertia Chern Ring Homomorphism and Reid–Fletcher Cyclic Quotient Formula -/

section ReidCyclicQuotient

/-- **Delocalized inertia Chern character ring homomorphism**
$\widetilde{\mathrm{ch}} \colon K_0 \to+* \prod_{s \in S} A_s$ assembling sectorwise ring
homomorphisms $\mathrm{ch}_s \colon K_0 \to+* A_s$. -/
@[expose]
def inertiaChernRingHom {K₀ : Type*} [Semiring K₀] {S : Type*}
    {A : S → Type*} [∀ s, Semiring (A s)] (chSector : ∀ s : S, K₀ →+* A s) :
    K₀ →+* (∀ s : S, A s) :=
  RingHom.pi chSector

/-- Sector component evaluation of `inertiaChernRingHom`. -/
@[simp, grind =]
theorem inertiaChernRingHom_apply {K₀ : Type*} [Semiring K₀] {S : Type*}
    {A : S → Type*} [∀ s, Semiring (A s)] (chSector : ∀ s : S, K₀ →+* A s) (e : K₀) (s : S) :
    inertiaChernRingHom chSector e s = chSector s e := rfl

/-- Local Kawasaki twisted-sector Riemann–Roch contribution
$$\frac{1}{r} \sum_{j = 1}^{r - 1} \frac{\zeta^{j b}}{\prod_{i = 1}^{d} (1 - \zeta^{-j a_i})}$$
of an isolated cyclic quotient singularity $\frac{1}{r}(a_1, \dots, a_d)$ for a line bundle of
local $\mu_r$-weight $b$. -/
@[expose]
def isolatedCyclicRRContribution (r : ℕ) (ζ : ℂ) {d : ℕ} (a : Fin d → ℕ) (b : ℕ) : ℂ :=
  (1 / (r : ℂ)) * ∑ j ∈ Finset.Ico 1 r,
    (ζ ^ (j * b)) / ∏ i : Fin d, (1 - (ζ ^ (j * a i))⁻¹)

/-- Total Kawasaki polarized orbifold Euler characteristic formula summing an untwisted main term
and a finite basket of isolated cyclic quotient singularities. -/
@[expose]
def cyclicKawasakiPolarizedRR {P : Type*} [Fintype P] (untwistedTerm : ℂ)
    (r : P → ℕ) (ζ : P → ℂ) {d : ℕ} (a : P → Fin d → ℕ) (b : P → ℕ) : ℂ :=
  untwistedTerm + ∑ p : P, isolatedCyclicRRContribution (r p) (ζ p) (a p) (b p)

private theorem sum_range_cast_mul_two (n : ℕ) :
    2 * (∑ m ∈ Finset.range n, (m : ℂ)) = (n : ℂ) * ((n : ℂ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sum_Ico_pow_primitiveRoot_of_lt {r : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) {t : ℕ} (ht1 : 1 ≤ t) (htr : t < r) :
    (∑ j ∈ Finset.Ico 1 r, (ζ ^ j) ^ t) = -1 := by
  let η : ℂ := ζ ^ t
  have hη1 : η ≠ 1 := by
    intro h1
    have hdvd : r ∣ t := hζ.dvd_of_pow_eq_one t h1
    have hle : r ≤ t := Nat.le_of_dvd (by omega) hdvd
    omega
  have hηr : η ^ r = 1 := by
    dsimp [η]
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hgeom : (∑ j ∈ Finset.range r, η ^ j) * (η - 1) = 0 := by
    rw [geom_sum_mul, hηr, sub_self]
  have hsum0 : ∑ j ∈ Finset.range r, η ^ j = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hη1)
  have hrange : Finset.range r = insert 0 (Finset.Ico 1 r) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero] at hsum0
  have hswap : (∑ j ∈ Finset.Ico 1 r, (ζ ^ j) ^ t) = ∑ j ∈ Finset.Ico 1 r, η ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [η]
    rw [← pow_mul, mul_comm, pow_mul]
  rw [hswap]
  exact eq_neg_of_add_eq_zero_right hsum0

/-- **Exact 1D Cyclotomic Dedekind–Fourier Sum** (Reid 1987): for every $r \ge 2$, every primitive
$r$-th root of unity $\zeta \in \mathbb{C}$, and every $b \in \mathbb{N}$,
$$\frac{1}{r} \sum_{j = 1}^{r - 1} \frac{\zeta^{j b}}{1 - (\zeta^j)^{-1}} =
  \frac{r - 1}{2 r} - \frac{b \bmod r}{r}.$$ -/
theorem cyclic_dedekind_fourier_sum {r : ℕ} (hr : 2 ≤ r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (b : ℕ) :
    isolatedCyclicRRContribution r ζ (fun _ : Fin 1 ↦ 1) b =
      ((r : ℂ) - 1) / (2 * (r : ℂ)) - ((b % r : ℕ) : ℂ) / (r : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let q : ℕ := b % r
  have hq_lt : q < r := Nat.mod_lt b (by omega)
  have hterm : ∀ j ∈ Finset.Ico 1 r,
      (ζ ^ (j * b)) / (∏ _i : Fin 1, (1 - (ζ ^ (j * 1))⁻¹)) =
        (∑ s ∈ Finset.range q, (ζ ^ j) ^ (s + 1)) +
          (1 / (r : ℂ)) * ∑ m ∈ Finset.range r, (m : ℂ) * (ζ ^ j) ^ (m + 1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    let ω : ℂ := ζ ^ j
    have hω0 : ω ≠ 0 := pow_ne_zero j (hζ.ne_zero (by omega))
    have hω1 : ω ≠ 1 := by
      intro h1
      have hdvd : r ∣ j := hζ.dvd_of_pow_eq_one j h1
      have hle : r ≤ j := Nat.le_of_dvd (by omega) hdvd
      omega
    have hsub : ω - 1 ≠ 0 := sub_ne_zero.mpr hω1
    have hωr : ω ^ r = 1 := by
      dsimp [ω]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hjb : ζ ^ (j * b) = ω ^ q := by
      have hb_div : b = r * (b / r) + q := (Nat.div_add_mod b r).symm
      rw [pow_mul]
      change ω ^ b = ω ^ q
      rw [hb_div, pow_add, pow_mul, hωr, one_pow, one_mul]
    have hprod1 : (∏ _i : Fin 1, (1 - (ζ ^ (j * 1))⁻¹)) = 1 - ω⁻¹ := by
      simp [ω]
    rw [hjb, hprod1]
    have hgeom_r : ∑ m ∈ Finset.range r, ω ^ m = 0 := by
      have h0 : (∑ m ∈ Finset.range r, ω ^ m) * (ω - 1) = 0 := by
        rw [geom_sum_mul, hωr, sub_self]
      exact (mul_eq_zero.mp h0).resolve_right hsub
    have htel : (∑ m ∈ Finset.range r,
        (((m + 1 : ℕ) : ℂ) * ω ^ (m + 1) - (m : ℂ) * ω ^ m)) = (r : ℂ) := by
      have hs := Finset.sum_range_sub (fun m : ℕ ↦ (m : ℂ) * ω ^ m) r
      simpa [hωr] using hs
    have hweighted : (ω - 1) * (∑ m ∈ Finset.range r, (m : ℂ) * ω ^ (m + 1)) = (r : ℂ) * ω := by
      have hlin : (∑ m ∈ Finset.range r, (m : ℂ) * ω ^ m) * (ω - 1) = (r : ℂ) := by
        calc
          (∑ m ∈ Finset.range r, (m : ℂ) * ω ^ m) * (ω - 1)
            = (∑ m ∈ Finset.range r, (((m + 1 : ℕ) : ℂ) * ω ^ (m + 1) - (m : ℂ) * ω ^ m)) -
                ω * ∑ m ∈ Finset.range r, ω ^ m := by
                rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                push_cast
                ring
          _ = (r : ℂ) := by rw [htel, hgeom_r, mul_zero, sub_zero]
      calc
        (ω - 1) * (∑ m ∈ Finset.range r, (m : ℂ) * ω ^ (m + 1))
          = ((∑ m ∈ Finset.range r, (m : ℂ) * ω ^ m) * (ω - 1)) * ω := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [pow_succ]
              ring
        _ = (r : ℂ) * ω := by rw [hlin]
    have hgeom_q : (ω - 1) * (∑ s ∈ Finset.range q, ω ^ (s + 1)) = (ω ^ q - 1) * ω := by
      calc
        (ω - 1) * (∑ s ∈ Finset.range q, ω ^ (s + 1))
          = ((∑ s ∈ Finset.range q, ω ^ s) * (ω - 1)) * ω := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [pow_succ]
              ring
        _ = (ω ^ q - 1) * ω := by rw [geom_sum_mul]
    have hdenom : 1 - ω⁻¹ ≠ 0 := by
      intro hz
      have h1 : ω⁻¹ = 1 := (sub_eq_zero.mp hz).symm
      exact hω1 (inv_eq_one.mp h1)
    rw [div_eq_iff hdenom]
    have hrel : 1 - ω⁻¹ = (ω - 1) / ω := by field_simp [hω0]
    rw [hrel]
    have hrhs : ((∑ s ∈ Finset.range q, ω ^ (s + 1)) +
        1 / (r : ℂ) * ∑ m ∈ Finset.range r, (m : ℂ) * ω ^ (m + 1)) * ((ω - 1) / ω) =
        ((ω - 1) * (∑ s ∈ Finset.range q, ω ^ (s + 1)) +
          (1 / (r : ℂ)) * ((ω - 1) * ∑ m ∈ Finset.range r, (m : ℂ) * ω ^ (m + 1))) / ω := by
      ring
    rw [hrhs, hgeom_q, hweighted]
    field_simp [hr0, hω0]
    ring
  unfold isolatedCyclicRRContribution
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum1 : (∑ j ∈ Finset.Ico 1 r, ∑ s ∈ Finset.range q, (ζ ^ j) ^ (s + 1)) = -(q : ℂ) := by
    rw [Finset.sum_comm]
    have hs_eval : ∀ s ∈ Finset.range q,
        (∑ j ∈ Finset.Ico 1 r, (ζ ^ j) ^ (s + 1)) = -1 := by
      intro s hs
      rw [Finset.mem_range] at hs
      exact sum_Ico_pow_primitiveRoot_of_lt hζ (by omega) (by omega)
    rw [Finset.sum_congr rfl hs_eval]
    simp
  have hsum2 : (∑ j ∈ Finset.Ico 1 r, ∑ m ∈ Finset.range r, (m : ℂ) * (ζ ^ j) ^ (m + 1)) =
      (r : ℂ) * ((r : ℂ) - 1) / 2 := by
    rw [Finset.sum_comm]
    have hr_succ : r = (r - 1) + 1 := by omega
    have hsplit := Finset.sum_range_succ
      (fun m ↦ ∑ j ∈ Finset.Ico 1 r, (m : ℂ) * (ζ ^ j) ^ (m + 1)) (r - 1)
    rw [← hr_succ] at hsplit
    rw [hsplit]
    have hm_lt : ∀ m ∈ Finset.range (r - 1),
        (∑ j ∈ Finset.Ico 1 r, (m : ℂ) * (ζ ^ j) ^ (m + 1)) = -(m : ℂ) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [← Finset.mul_sum, sum_Ico_pow_primitiveRoot_of_lt hζ (by omega) (by omega)]
      ring
    have hm_top : (∑ j ∈ Finset.Ico 1 r, ((r - 1 : ℕ) : ℂ) * (ζ ^ j) ^ r) =
        ((r : ℂ) - 1) ^ 2 := by
      have h1 : ∀ j ∈ Finset.Ico 1 r, ((r - 1 : ℕ) : ℂ) * (ζ ^ j) ^ r = (r : ℂ) - 1 := by
        intro j _
        have hpow1 : (ζ ^ j) ^ r = 1 := by
          rw [← pow_mul, mul_comm j r, pow_mul, hζ.pow_eq_one, one_pow]
        rw [hpow1, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hm_lt, hm_top, Finset.sum_neg_distrib]
    have hgauss := sum_range_cast_mul_two (r - 1)
    have hcast_sub : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast_sub] at hgauss
    have hhalf : (∑ m ∈ Finset.range (r - 1), (m : ℂ)) =
        ((r : ℂ) - 1) * ((r : ℂ) - 2) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
      calc
        (∑ m ∈ Finset.range (r - 1), (m : ℂ)) * 2
          = 2 * ∑ m ∈ Finset.range (r - 1), (m : ℂ) := by ring
        _ = ((r : ℂ) - 1) * ((r : ℂ) - 1 - 1) := hgauss
        _ = ((r : ℂ) - 1) * ((r : ℂ) - 2) := by ring
    rw [hhalf]
    ring
  rw [hsum1, hsum2]
  dsimp [q]
  field_simp [hr0]
  ring

/-- **Multiplicativity of $\mathrm{ch}_g$ and Reid–Fletcher Cyclic Quotient Riemann–Roch Theorem**
(Kawasaki 1979; Reid 1987):
1. `kawasakiTwistedChern` is multiplicative on tensor products over $\mathbb{C}$;
2. `inertiaChernRingHom` preserves multiplication into $\mathbb{C}^S$;
3. Over an isolated cyclic point $\frac{1}{r}(a_1, \dots, a_d)$ ($r \ge 2$, $\gcd(a_i, r) = 1$,
   `IsPrimitiveRoot ζ r`), every twisted normal Koszul denominator $\prod_i (1 - \zeta^{-j a_i})$
   ($1 \le j < r$) is non-zero;
4. On $\mathbb{P}(1, r)$ ($r \ge 2$), adding the untwisted integral
   $\frac{b}{r} + \frac{r + 1}{2 r}$ to `isolatedCyclicRRContribution r ζ (fun _ ↦ 1) b` yields
   the exact integer section dimension $\lfloor b / r \rfloor + 1$ for every $b \in \mathbb{N}$. -/
theorem reid_orbifold_rr_cyclic {r : ℕ} (hr : 2 ≤ r) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) :
    (∀ (E₁ E₂ : EigenbundleDecomposition.{0, 0, w} ℂ ℂ),
      kawasakiTwistedChern (E₁.tensor E₂) =
        kawasakiTwistedChern E₁ * kawasakiTwistedChern E₂) ∧
    (∀ {K₀ : Type u} [CommRing K₀] {S : Type v} (chS : S → (K₀ →+* ℂ)) (x y : K₀),
      inertiaChernRingHom chS (x * y) =
        inertiaChernRingHom chS x * inertiaChernRingHom chS y) ∧
    (∀ {d : ℕ} (a : Fin d → ℕ), (∀ i : Fin d, Nat.Coprime (a i) r) →
        ∀ j : ℕ, 1 ≤ j → j < r →
      (∏ i : Fin d, (1 - (ζ ^ (j * a i))⁻¹)) ≠ 0) ∧
    ∀ b : ℕ,
      ((b : ℂ) / (r : ℂ) + ((r : ℂ) + 1) / (2 * (r : ℂ))) +
          isolatedCyclicRRContribution r ζ (fun _ : Fin 1 ↦ 1) b =
        ((b / r + 1 : ℕ) : ℂ) := by
  refine ⟨fun E₁ E₂ ↦ kawasakiTwistedChern_tensor E₁ E₂,
    fun chS x y ↦ map_mul (inertiaChernRingHom chS) x y, ?_, fun b ↦ ?_⟩
  · intro d a hcop j hj1 hjr
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have hpow_ne1 : ζ ^ (j * a i) ≠ 1 := by
      intro h1
      have hdvd : r ∣ j * a i := hζ.dvd_of_pow_eq_one (j * a i) h1
      have hdvd_j : r ∣ j := (hcop i).symm.dvd_of_dvd_mul_right hdvd
      have hle : r ≤ j := Nat.le_of_dvd (by omega) hdvd_j
      omega
    intro hzero
    have hinv1 : (ζ ^ (j * a i))⁻¹ = 1 := (sub_eq_zero.mp hzero).symm
    exact hpow_ne1 (inv_eq_one.mp hinv1)
  · have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [cyclic_dedekind_fourier_sum hr hζ b]
    have hdiv : ((b : ℂ) - ((b % r : ℕ) : ℂ)) = (r : ℂ) * ((b / r : ℕ) : ℂ) := by
      have hb_eq : (r * (b / r) + b % r : ℕ) = b := Nat.div_add_mod b r
      have hcast : ((r : ℂ) * ((b / r : ℕ) : ℂ) + ((b % r : ℕ) : ℂ)) = (b : ℂ) := by
        exact_mod_cast hb_eq
      linear_combination -hcast
    calc
      ((b : ℂ) / (r : ℂ) + ((r : ℂ) + 1) / (2 * (r : ℂ))) +
          (((r : ℂ) - 1) / (2 * (r : ℂ)) - ((b % r : ℕ) : ℂ) / (r : ℂ))
        = ((b : ℂ) - ((b % r : ℕ) : ℂ)) / (r : ℂ) + (2 * (r : ℂ)) / (2 * (r : ℂ)) := by ring
      _ = ((r : ℂ) * ((b / r : ℕ) : ℂ)) / (r : ℂ) + 1 := by
          rw [hdiv, div_self (mul_ne_zero two_ne_zero hr0)]
      _ = ((b / r : ℕ) : ℂ) + 1 := by rw [mul_div_cancel_left₀ _ hr0]
      _ = ((b / r + 1 : ℕ) : ℂ) := by push_cast; ring

end ReidCyclicQuotient

/-! ### 3. Stack Vector Bundles and Smooth Proper Deligne–Mumford Stacks -/

section StackVectorBundles

/-- A **vector bundle** (finite locally free sheaf) on a scheme stack
`𝒳 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}`, assigning to each test scheme `T` a functor
`fiber T : 𝒳.obj (.mk (op T)) ⥤ TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T` together with
pullback transition isomorphisms along scheme morphisms `h : T' ⟶ T`. -/
structure StackVectorBundle (𝒳 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) where
  /-- Fiberwise functor from `𝒳(T)` to finite locally free sheaves on `T`. -/
  fiber : ∀ (T : Scheme.{u}),
    𝒳.obj (.mk (op T)) ⥤ TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf T
  /-- Pullback transition isomorphism `(fiber T').obj (h^* x) ≅ h^* ((fiber T).obj x)` along
  `h : T' ⟶ T`. -/
  pullbackObjIso : ∀ {T T' : Scheme.{u}} (h : T' ⟶ T) (x : 𝒳.obj (.mk (op T))),
    (fiber T').obj ((𝒳.map h.op.toLoc).toFunctor.obj x) ≅
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback h).obj ((fiber T).obj x)

namespace StackVectorBundle

/-- Free vector bundle $\mathcal{O}_{\mathcal{X}}^{\oplus I}$ of finite index `I` on `𝒳`. -/
@[expose]
def free (𝒳 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) (I : Type u) [Finite I] :
    StackVectorBundle 𝒳 where
  fiber T := (Functor.const _).obj (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free T I)
  pullbackObjIso h _ := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFreeIso h I).symm

/-- Trivial rank-$1$ structure line bundle $\mathcal{O}_{\mathcal{X}}$ on `𝒳`. -/
@[expose]
def trivial (𝒳 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) : StackVectorBundle 𝒳 :=
  free 𝒳 (ULift.{u} (Fin 1))

instance instInhabited (𝒳 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) :
    Inhabited (StackVectorBundle 𝒳) :=
  ⟨trivial 𝒳⟩

/-- Tensor product $E_1 \otimes E_2$ of two vector bundles on `𝒳`. -/
def tensor {𝒳 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
    (E₁ E₂ : StackVectorBundle 𝒳) : StackVectorBundle 𝒳 where
  fiber T :=
    { obj := fun x ↦ (E₁.fiber T).obj x ⊗ (E₂.fiber T).obj x
      map := fun f ↦ (E₁.fiber T).map f ⊗ₘ (E₂.fiber T).map f
      map_id := fun x ↦ by simp
      map_comp := fun f g ↦ by
        rw [Functor.map_comp, Functor.map_comp, ← tensorHom_comp_tensorHom] }
  pullbackObjIso {T T'} h x :=
    let A := (E₁.fiber T).obj x
    let B := (E₂.fiber T).obj x
    have h1 :
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback h).obj A ⊗
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback h).obj B).obj =
        (Scheme.Modules.pullback h).obj A.obj ⊗ (Scheme.Modules.pullback h).obj B.obj := by
      change ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback h).obj A).obj ⊗
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback h).obj B).obj = _
      rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj]
    have h2 :
        (Scheme.Modules.pullback h).obj (A.obj ⊗ B.obj) =
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback h).obj (A ⊗ B)).obj :=
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj h (A ⊗ B)).symm
    (E₁.pullbackObjIso h x ⊗ᵢ E₂.pullbackObjIso h x) ≪≫
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T')
        (eqToIso h1 ≪≫ ((Scheme.Modules.pullbackTensorLeftIso h A.obj).app B.obj).symm ≪≫
          eqToIso h2)

/-- Pullback $f^* F$ of a stack vector bundle `F` along a strong transformation `f : 𝒳 ⟶ 𝒴`. -/
@[expose]
def pullback {𝒳 𝒴 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
    (f : CategoryTheory.Pseudofunctor.StrongTrans 𝒳 𝒴) (F : StackVectorBundle 𝒴) :
    StackVectorBundle 𝒳 where
  fiber T := (f.app (.mk (op T))).toFunctor ⋙ F.fiber T
  pullbackObjIso {T T'} h x :=
    (F.fiber T').mapIso
      { hom := (f.naturality h.op.toLoc).hom.toNatTrans.app x
        inv := (f.naturality h.op.toLoc).inv.toNatTrans.app x
        hom_inv_id := by simp [← Cat.Hom₂.comp_app]
        inv_hom_id := by simp [← Cat.Hom₂.comp_app] } ≪≫
      F.pullbackObjIso h ((f.app (.mk (op T))).toFunctor.obj x)

/-- Pullback of a scheme vector bundle `F : FiniteLocallyFreeSheaf MX` along a morphism
`φ : π₀(𝒳) ⟶ yoneda.obj MX ⋙ uliftFunctor` to a scheme `MX`. -/
@[expose]
def ofCoarse (𝒳 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
    [PaperLib.CategoryTheory.Pseudofunctor.IsInGroupoids 𝒳]
    {MX : Scheme.{u}}
    (φ : PaperLib.CategoryTheory.Pseudofunctor.isoClassPresheaf 𝒳 ⟶
      yoneda.obj MX ⋙ uliftFunctor.{u + 1, u})
    (F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf MX) : StackVectorBundle 𝒳 where
  fiber T :=
    { obj := fun x ↦
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
          (φ.app (op T) (PaperLib.CategoryTheory.Pseudofunctor.IsoClass.mk x)).down).obj F
      map := fun {x y} g ↦ eqToHom (by
        have hiso : PaperLib.CategoryTheory.Pseudofunctor.IsoClass.mk (ℱ := 𝒳) x =
            PaperLib.CategoryTheory.Pseudofunctor.IsoClass.mk (ℱ := 𝒳) y :=
          PaperLib.CategoryTheory.Pseudofunctor.IsoClass.mk_eq_mk_iff.mpr ⟨asIso g⟩
        rw [hiso])
      map_id := fun _ ↦ by simp
      map_comp := fun _ _ ↦ by simp }
  pullbackObjIso {T T'} h x :=
    have hnat : (φ.app (op T') (PaperLib.CategoryTheory.Pseudofunctor.IsoClass.mk
        ((𝒳.map h.op.toLoc).toFunctor.obj x))).down =
        h ≫ (φ.app (op T) (PaperLib.CategoryTheory.Pseudofunctor.IsoClass.mk x)).down := by
      have happ := congrArg
        (fun m ↦ (m (PaperLib.CategoryTheory.Pseudofunctor.IsoClass.mk x)).down)
        (φ.naturality h.op)
      exact happ
    eqToIso (congrArg
      (fun k : T' ⟶ MX ↦ (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback k).obj F)
      hnat) ≪≫
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp h _).symm.app F)

end StackVectorBundle

/-- **Equivariant inertia trace** $\mathrm{tr}_K(g \mid E_x) \in K$ of a $K$-valued inertia object
$p = (x, g) \in (\mathrm{I}\mathcal{X})(\mathrm{Spec}\,K)$ on the fiber of $E :
\mathrm{StackVectorBundle}\,\mathcal{X}$. -/
def stackInertiaTrace (K : Type u) [Field K]
    {𝒳 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
    (E : StackVectorBundle 𝒳)
    (p : (𝒳.inertiaPseudofunctor).obj (.mk (op (Spec (.of K))))) : K :=
  let V := moduleSpecΓFunctor.obj ((E.fiber (Spec (.of K))).obj p.obj).obj
  have : Module.Finite K V :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ
      ((E.fiber (Spec (.of K))).obj p.obj)).1
  LinearMap.trace K V
    (moduleSpecΓFunctor.map ((E.fiber (Spec (.of K))).map p.aut.asIso.hom).hom).hom

/-- On the untwisted identity section $e_{\mathcal{X}}(x) = (x, \mathrm{id}_x)$,
`stackInertiaTrace` equals the fiber vector-space rank $\dim_K \Gamma(\mathrm{Spec}\,K, E_x)$ in
$K$. -/
@[simp, grind =]
theorem stackInertiaTrace_idSection (K : Type u) [Field K]
    {𝒳 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
    (E : StackVectorBundle 𝒳) (x : 𝒳.obj (.mk (op (Spec (.of K))))) :
    stackInertiaTrace K E
      ((CategoryTheory.InertiaCat.idSection (𝒳.obj (.mk (op (Spec (.of K)))))).obj x) =
      (Module.finrank K
        (moduleSpecΓFunctor.obj ((E.fiber (Spec (.of K))).obj x).obj) : K) := by
  let V := moduleSpecΓFunctor.obj ((E.fiber (Spec (.of K))).obj x).obj
  have : Module.Finite K V :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ
      ((E.fiber (Spec (.of K))).obj x)).1
  have hmap : (moduleSpecΓFunctor.map
      ((E.fiber (Spec (.of K))).map (𝟙 x)).hom).hom =
      (LinearMap.id : V →ₗ[K] V) := by
    rw [(E.fiber (Spec (.of K))).map_id]
    change (moduleSpecΓFunctor.map (𝟙 _)).hom = LinearMap.id
    rw [moduleSpecΓFunctor.map_id]
    rfl
  unfold stackInertiaTrace
  change LinearMap.trace K V
      (moduleSpecΓFunctor.map ((E.fiber (Spec (.of K))).map (𝟙 x)).hom).hom =
    (Module.finrank K V : K)
  rw [hmap, LinearMap.trace_id]

/-- Geometric predicate asserting that $(\mathcal{X}, s_{\mathcal{X}})$ is a **nonempty smooth
proper Deligne–Mumford stack over $\mathrm{Spec}\,K$** with finite diagonal: $\mathcal{X}$ is a
Deligne–Mumford stack with finite diagonal admitting a nonempty smooth $K$-scheme étale atlas over
$s_{\mathcal{X}}$ and a Keel–Mori coarse moduli algebraic space covered up to proper surjective
base change by a $K$-morphism from a nonempty proper $K$-scheme. -/
@[expose]
def IsSmoothProperDMStackOver (K : Type u) [Field K]
    (𝒳 : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
    (sX : PaperLib.CategoryTheory.Pseudofunctor.isoClassPresheaf 𝒳 ⟶
      yoneda.obj (Spec (.of K)) ⋙ uliftFunctor.{u + 1, u}) : Prop :=
  PaperLib.AlgebraicGeometry.Stack.IsDeligneMumfordStack 𝒳 ∧
    PaperLib.AlgebraicGeometry.Stack.HasFiniteDiagonal 𝒳 ∧
    (∃ (U : Scheme.{u}) (_ : Nonempty U) (_ : Scheme.Over U (Spec (.of K)))
        (_ : Smooth (U ↘ Spec (.of K))) (u : 𝒳.obj (.mk (op U))),
      PaperLib.AlgebraicGeometry.Stack.StackEtaleAtlas 𝒳 u ∧
        sX.app (op U) (PaperLib.CategoryTheory.Pseudofunctor.IsoClass.mk u) =
          ULift.up (U ↘ Spec (.of K))) ∧
    ∃ (M : TauCeti.AlgebraicGeometry.SchemePresheaf.{u})
      (φ : PaperLib.CategoryTheory.Pseudofunctor.isoClassPresheaf 𝒳 ⟶
        M ⋙ uliftFunctor.{u + 1, u})
      (sM : M ⟶ yoneda.obj (Spec (.of K)))
      (Z : Scheme.{u}) (_ : Nonempty Z) (_ : Scheme.Over Z (Spec (.of K)))
      (_ : IsProper (Z ↘ Spec (.of K))) (p : yoneda.obj Z ⟶ M),
      PaperLib.AlgebraicGeometry.Stack.IsCoarseModuliAlgSpace 𝒳 φ ∧
        φ ≫ Functor.whiskerRight sM uliftFunctor.{u + 1, u} = sX ∧
        (∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ M),
          ∃ (W : Scheme.{u}) (fW : W ⟶ T) (liftW : W ⟶ Z),
            IsProper fW ∧ Surjective fW ∧ yoneda.map fW ≫ g = yoneda.map liftW ≫ p) ∧
        p ≫ sM = yoneda.map (Z ↘ Spec (.of K))

/-- Every nonempty smooth proper $K$-scheme $X$ defines a canonical smooth proper Deligne–Mumford
stack over $\mathrm{Spec}\,K$ via `discreteSchPseudofunctor (yoneda.obj X)`. -/
theorem isSmoothProperDMStackOver_discrete_yoneda (K : Type u) [Field K] (X : Scheme.{u})
    [Nonempty X] [Scheme.Over X (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] [IsProper (X ↘ Spec (.of K))] :
    IsSmoothProperDMStackOver K
      (PaperLib.AlgebraicGeometry.Stack.discreteSchPseudofunctor (yoneda.obj X))
      ((PaperLib.AlgebraicGeometry.Stack.isoClassPresheafDiscreteSchIso (yoneda.obj X)).hom ≫
        Functor.whiskerRight (yoneda.map (X ↘ Spec (.of K))) uliftFunctor.{u + 1, u}) := by
  have hterm_eq : (X ↘ Spec (.of K)) ≫ terminal.from (Spec (.of K)) = terminal.from X :=
    terminal.hom_ext _ _
  have hsepX : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← hterm_eq]
    infer_instance
  refine ⟨PaperLib.AlgebraicGeometry.Stack.isDeligneMumfordStack_discrete_yoneda X,
    PaperLib.AlgebraicGeometry.Stack.hasFiniteDiagonal_discrete_yoneda_of_isSeparated X, ?_, ?_⟩
  · refine ⟨X, inferInstance, inferInstance, inferInstance, ULift.up (Discrete.mk (𝟙 X)), ?_,
      congrArg ULift.up (Category.id_comp (X ↘ Spec (.of K)))⟩
    exact PaperLib.AlgebraicGeometry.Stack.stackEtaleAtlas_discrete_of_etaleAtlas
      (TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj X)))
  · refine ⟨yoneda.obj X,
      (PaperLib.AlgebraicGeometry.Stack.isoClassPresheafDiscreteSchIso (yoneda.obj X)).hom,
      yoneda.map (X ↘ Spec (.of K)), X, inferInstance, inferInstance, inferInstance,
      𝟙 (yoneda.obj X), PaperLib.AlgebraicGeometry.Stack.isCoarseModuliAlgSpace_discrete_yoneda X,
      rfl, ?_, Category.id_comp _⟩
    intro T g
    refine ⟨T, 𝟙 T, yoneda.preimage g, inferInstance, inferInstance, ?_⟩
    simp

end StackVectorBundles

/-! ### 4. Concrete Witness: Hilbert Series of $\mathbb{P}(1, 2)$ and Hypothesis Sharpness -/

section WeightedP12Witness

/-- **Non-Degenerate Concrete Witness: Hilbert Series of $\mathbb{P}(1, 2)$ via Kawasaki RR**
(Kawasaki 1979): on the weighted projective line $\mathbb{P}(1, 2)$, for every $k \in \mathbb{N}$:
1. Summing the untwisted term $\frac{k}{2} + \frac{3}{4}$ and the $g = -1$ twisted-point term
   $\frac{(-1)^k}{4}$ yields $\lfloor k / 2 \rfloor + 1$;
2. The weighted degree-$k$ monomial set $\{(i, j) \in \mathbb{N}^2 \mid i + 2 j = k\}$ of
   $\mathbb{C}[x_0, x_1]_k$ ($\deg x_0 = 1$, $\deg x_1 = 2$) has cardinality $\lfloor k / 2 \rfloor
   + 1$;
3. The local cyclic contribution `isolatedCyclicRRContribution 2 (-1) (fun _ ↦ 1) k` equals
   $\frac{(-1)^k}{4}$. -/
private theorem kawasaki_weighted_p12_witness (k : ℕ) :
    ((k : ℚ) / 2 + 3 / 4 + (-1 : ℚ) ^ k / 4 = ((k / 2 + 1 : ℕ) : ℚ)) ∧
    (((Finset.Iic k ×ˢ Finset.Iic k).filter fun p : ℕ × ℕ ↦ p.1 + 2 * p.2 = k).card =
      k / 2 + 1) ∧
    isolatedCyclicRRContribution 2 (-1 : ℂ) (fun _ : Fin 1 ↦ 1) k = (-1 : ℂ) ^ k / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hdiv : (m + m) / 2 = m := by omega
      have heven : Even (m + m) := ⟨m, rfl⟩
      rw [hdiv, heven.neg_one_pow]
      push_cast
      ring
    · have hdiv : (2 * m + 1) / 2 = m := by omega
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [hdiv, hodd.neg_one_pow]
      push_cast
      ring
  · rw [← Finset.card_range (k / 2 + 1)]
    symm
    refine Finset.card_bij (fun j _ ↦ (k - 2 * j, j)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro j₁ _ j₂ _ heq
      exact (Prod.mk.inj heq).2
    · rintro ⟨i, j⟩ hmem
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic] at hmem
      refine ⟨j, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
  · unfold isolatedCyclicRRContribution
    have hIco : Finset.Ico 1 2 = {1} := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hIco, Finset.sum_singleton]
    simp only [one_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    norm_num
    ring

/-- **Hypothesis-Sharpness Witness (Necessity of Twisted Sectors in Kawasaki RR)**: on
$\mathbb{P}(1, 2)$, for every $k \in \mathbb{N}$ the untwisted integral $\frac{k}{2} + \frac{3}{4}$
alone is strictly non-integral ($\frac{2 k + 3}{4} \notin \mathbb{Z}$), so omitting the $g = -1$
twisted sector never yields a valid integer Euler characteristic. -/
theorem not_int_kawasaki_untwisted_weighted_p12 (k : ℕ) :
    ¬ ∃ n : ℤ, (k : ℚ) / 2 + 3 / 4 = (n : ℚ) := by
  rintro ⟨n, hn⟩
  have h4 : (2 * (k : ℚ) + 3) = 4 * (n : ℚ) := by linarith
  have hz : (2 * (k : ℤ) + 3 : ℤ) = 4 * n := by exact_mod_cast h4
  omega

/-- **Hypothesis-Sharpness Witness (Necessity of $\mu \ne 1$ in Normal Koszul Denominators)**:
at the trivial eigenvalue $\mu = 1$, `koszulNormalEuler 1 0 = 0`, which is not a unit in any
nontrivial commutative $C$-algebra $A$. -/
theorem not_isUnit_koszulNormalEuler_one {C : Type u} [Field C]
    {A : Type v} [CommRing A] [Algebra C A] [Nontrivial A] :
    ¬ IsUnit (koszulNormalEuler (1 : C) (0 : A)) := by
  have hz : koszulNormalEuler (1 : C) (0 : A) = 0 := by
    simp [koszulNormalEuler]
  rw [hz]
  exact not_isUnit_zero

end WeightedP12Witness

end PaperLib.AlgebraicGeometry.Cohomology
