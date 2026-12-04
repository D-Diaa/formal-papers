/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Euler Derivations and Graded Euler Tangent Modules

On projective space $\mathbb{P}^n_K = \mathrm{Proj}\,K[X_0, \dots, X_n]$, the tangent bundle sits
in Euler's exact sequence $0 \to \mathcal{O}_{\mathbb{P}^n_K} \to
\mathcal{O}_{\mathbb{P}^n_K}(1)^{\oplus (n + 1)} \to \mathcal{T}_{\mathbb{P}^n_K} \to 0$. This
module develops its graded coordinate-ring avatar in arbitrary degree $m \in \mathbb{N}$ via the
multivariate Euler derivation and the graded Euler linear map, strictly under standard Lean axioms:

1. **Multivariate Euler derivation and eigenspace homogeneity
   (`PaperLib.MvPolynomial.eulerDerivation`)**:
   - Over any commutative semiring $R$ and finite index type $\sigma$,
     `PaperLib.MvPolynomial.eulerDerivation R` is the $R$-derivation
     $\sum_{i \in \sigma} X_i \, \partial_i$ on `MvPolynomial σ R`, fixing each coordinate $X_i$,
     annihilating constants, and acting on each monomial $r X^d$ by scalar multiplication by its
     total degree $\sum_{i \in \mathrm{supp}(d)} d_i$.
   - Every degree-$m$ homogeneous polynomial $f$ satisfies $\mathsf{E}_R(f) = m \cdot f$
     (`PaperLib.MvPolynomial.eulerDerivation_of_isHomogeneous`), and over any commutative ring $R$
     without nonzero $\mathbb{N}$-torsion (`[NoZeroSMulDivisors ℕ R]`), homogeneity of degree $m$
     is equivalent to $\mathsf{E}_R(f) = m \cdot f$
     (`PaperLib.MvPolynomial.isHomogeneous_iff_eulerDerivation_eq`).
2. **Graded Euler linear map and twisted Euler tangent modules
   (`PaperLib.MvPolynomial.eulerHomogMap`, `PaperLib.MvPolynomial.EulerTangentModule`)**:
   - For $m \in \mathbb{N}$, `PaperLib.MvPolynomial.eulerHomogMap σ R m` sends a homogeneous
     polynomial $g \in A_m(\sigma, R)$ to $(X_i g)_{i \in \sigma} \in
     (\sigma \to A_{m + 1}(\sigma, R))$, with quotient $R$-module
     `PaperLib.MvPolynomial.EulerTangentModule σ R m`.
   - Over any commutative ring $R$ and nonempty index set $\sigma$,
     `PaperLib.MvPolynomial.eulerHomogMap σ R m` is injective (contrasting with empty $\sigma$ over
     a nontrivial ring, where it fails to be injective at $m = 0$ while the quotient is
     subsingleton).
   - Over a field $K$ and a finite nonempty index set $\sigma$ of cardinality $N = |\sigma| \ge 1$,
     the multichoose bound $N.\mathrm{multichoose}\,m \le N \cdot N.\mathrm{multichoose}\,(m + 1)$
     guards natural subtraction, and
     $\dim_K \mathrm{ET}_m(\sigma, K) = N \binom{N + m}{m + 1} - \binom{N + m - 1}{m}$,
     specializing to $(n + 1)^2 - 1 = n(n + 2)$ at $m = 0$ when $N = n + 1$.

## Main definitions

* `PaperLib.MvPolynomial.eulerDerivation`: the multivariate Euler derivation
  $\sum_{i \in \sigma} X_i \partial_i$ on `MvPolynomial σ R`.
* `PaperLib.MvPolynomial.eulerHomogMap`, `PaperLib.MvPolynomial.EulerTangentModule`,
  `PaperLib.MvPolynomial.mkEulerTangentModule`: the graded Euler linear map
  $A_m(\sigma, R) \to (\sigma \to A_{m + 1}(\sigma, R))$, its quotient module
  $\mathrm{ET}_m(\sigma, R)$, and the canonical quotient projection.

## Main results

* `PaperLib.MvPolynomial.eulerDerivation_of_isHomogeneous`,
  `PaperLib.MvPolynomial.isHomogeneous_iff_eulerDerivation_eq`: Euler's homogeneous eigenspace
  identity and its converse under `[NoZeroSMulDivisors ℕ R]`.
* `PaperLib.MvPolynomial.eulerHomogMap_injective`,
  `PaperLib.MvPolynomial.not_injective_eulerHomogMap_zero_of_isEmpty`,
  `PaperLib.MvPolynomial.ker_mkEulerTangentModule`,
  `PaperLib.MvPolynomial.mkEulerTangentModule_surjective`: exactness and empty-index boundary
  behavior of the graded Euler sequence.
* `PaperLib.MvPolynomial.multichoose_card_le_card_mul_multichoose_succ`,
  `PaperLib.MvPolynomial.finrank_eulerTangentModule`,
  `PaperLib.MvPolynomial.finrank_eulerTangentModule_eq_choose`,
  `PaperLib.MvPolynomial.finrank_eulerTangentModule_zero`,
  `PaperLib.MvPolynomial.finrank_eulerTangentModule_zero_eq_mul`: dimension formulas for twisted
  Euler tangent modules.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977.
  DOI: `10.1007/978-1-4757-3849-0`
* C. Okonek, M. Schneider, H. Spindler, *Vector Bundles on Complex Projective Spaces*,
  Progress in Mathematics **3**, Birkhäuser, 1980.
  DOI: `10.1007/978-1-4757-1460-9`
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Multivariate Euler derivation and homogeneous eigenspaces -/

/-- The **Euler derivation** $\mathsf{E}_R = \sum_{i \in \sigma} X_i \frac{\partial}{\partial X_i}$
on `MvPolynomial σ R` over a commutative semiring $R$ and a finite variable index set $\sigma$. -/
noncomputable def eulerDerivation (R : Type*) [CommSemiring R] {σ : Type*} [Fintype σ] :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  ∑ i : σ, (X i : MvPolynomial σ R) • pderiv i

section EulerDerivationSemiring

variable {R σ : Type*} [CommSemiring R] [Fintype σ]

/-- Pointwise evaluation of `PaperLib.MvPolynomial.eulerDerivation` on a polynomial $f$. -/
@[grind =]
theorem eulerDerivation_apply (f : MvPolynomial σ R) :
    eulerDerivation R f = ∑ i : σ, X i * pderiv i f := by
  simp [eulerDerivation]

/-- The Euler derivation fixes every coordinate variable $X_i$. -/
@[simp]
theorem eulerDerivation_X (i : σ) :
    eulerDerivation R (X i : MvPolynomial σ R) = X i := by
  classical
  simp [eulerDerivation_apply, pderiv_X, Pi.single_apply]

/-- The Euler derivation annihilates every scalar constant $C(r)$. -/
theorem eulerDerivation_C (r : R) :
    eulerDerivation R (C r : MvPolynomial σ R) = 0 :=
  Derivation.map_algebraMap (eulerDerivation R) r

/-- On a monomial `monomial d r`, the Euler derivation multiplies by the total degree
$\sum_{i \in \mathrm{supp}(d)} d_i$. -/
@[simp]
theorem eulerDerivation_monomial (d : σ →₀ ℕ) (r : R) :
    eulerDerivation R (monomial d r) = (∑ i ∈ d.support, d i) • monomial d r := by
  rw [eulerDerivation_apply]
  simp_rw [X_mul_pderiv_monomial, ← Finset.sum_smul]
  have hsum : (∑ i : σ, d i) = ∑ i ∈ d.support, d i := by
    rw [← Finsupp.sum_fintype d (fun _ n ↦ n) (fun _ ↦ rfl), Finsupp.sum]
  rw [hsum]

/-- The $d$-th coefficient of `eulerDerivation R f` is $(\sum_{i \in \mathrm{supp}(d)} d_i)$ times
the $d$-th coefficient of $f$. -/
theorem coeff_eulerDerivation (d : σ →₀ ℕ) (f : MvPolynomial σ R) :
    (eulerDerivation R f).coeff d = (∑ i ∈ d.support, d i) • f.coeff d := by
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    classical
    rw [eulerDerivation_monomial, coeff_smul, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq, smul_add]

/-- **Euler's homogeneous eigenspace identity**: if $f \in R[X_\sigma]$ is homogeneous of degree
$m$, then $\mathsf{E}_R(f) = m \cdot f$. -/
theorem eulerDerivation_of_isHomogeneous {f : MvPolynomial σ R} {m : ℕ}
    (hf : f.IsHomogeneous m) :
    eulerDerivation R f = m • f := by
  rw [eulerDerivation_apply, hf.sum_X_mul_pderiv]

end EulerDerivationSemiring

section EulerDerivationRing

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- **Euler eigenspace characterization of homogeneity**: over a commutative ring $R$ without
nonzero $\mathbb{N}$-torsion (`[NoZeroSMulDivisors ℕ R]`), a multivariate polynomial
$f \in R[X_\sigma]$ is homogeneous of degree $m$ if and only if $\mathsf{E}_R(f) = m \cdot f$. -/
theorem isHomogeneous_iff_eulerDerivation_eq [NoZeroSMulDivisors ℕ R]
    {f : MvPolynomial σ R} {m : ℕ} :
    f.IsHomogeneous m ↔ eulerDerivation R f = m • f := by
  refine ⟨eulerDerivation_of_isHomogeneous, fun h d hd ↦ ?_⟩
  have hc := congrArg (fun g : MvPolynomial σ R ↦ g.coeff d) h
  rw [coeff_eulerDerivation, coeff_smul] at hc
  have heq : ∑ i ∈ d.support, d i = m := by
    rcases le_total (∑ i ∈ d.support, d i) m with hle | hle
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [add_smul] at hc
      have hk : k • f.coeff d = 0 := add_left_cancel (hc.symm.trans (add_zero _).symm)
      rcases eq_zero_or_eq_zero_of_smul_eq_zero hk with rfl | h0
      · omega
      · exact (hd h0).elim
    · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le hle
      rw [hk_eq, add_smul] at hc
      have hk : k • f.coeff d = 0 := add_left_cancel (hc.trans (add_zero _).symm)
      rcases eq_zero_or_eq_zero_of_smul_eq_zero hk with rfl | h0
      · omega
      · exact (hd h0).elim
  simpa [Finsupp.weight_apply, Finsupp.sum] using heq

end EulerDerivationRing

/-! ### 2. Graded Euler linear map and twisted Euler tangent modules -/

section EulerTangentModuleRing

/-- The **graded Euler linear map** $\varepsilon_{\sigma, R, m} : A_m(\sigma, R) \to
(\sigma \to A_{m + 1}(\sigma, R))$ sending a degree-$m$ homogeneous polynomial $g$ to the tuple
$(X_i g)_{i \in \sigma}$. -/
noncomputable def eulerHomogMap (σ R : Type*) [CommRing R] (m : ℕ) :
    homogeneousSubmodule σ R m →ₗ[R] (σ → homogeneousSubmodule σ R (m + 1)) where
  toFun g i := ⟨X i * (g : MvPolynomial σ R), by
    simpa [add_comm] using (isHomogeneous_X R i).mul g.2⟩
  map_add' g₁ g₂ := funext fun i ↦ Subtype.ext (mul_add (X i) g₁.1 g₂.1)
  map_smul' r g := funext fun i ↦ Subtype.ext (mul_smul_comm r (X i) g.1)

/-- Underlying polynomial value of the $i$-th coordinate of `PaperLib.MvPolynomial.eulerHomogMap`.
-/
@[simp, grind =]
theorem coe_eulerHomogMap_apply {σ R : Type*} [CommRing R] {m : ℕ}
    (g : homogeneousSubmodule σ R m) (i : σ) :
    ((eulerHomogMap σ R m g i : homogeneousSubmodule σ R (m + 1)) : MvPolynomial σ R) =
      X i * (g : MvPolynomial σ R) := by
  rfl

/-- The **degree-$m$ twisted Euler tangent module**
$\mathrm{ET}_m(\sigma, R) = (\sigma \to A_{m + 1}(\sigma, R)) /
\mathrm{im}(\varepsilon_{\sigma, R, m})$, modeling global sections of the twisted tangent bundle
$\mathcal{T}_{\mathbb{P}(\sigma)}(m)$ in Euler's sequence. -/
abbrev EulerTangentModule (σ R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  (σ → homogeneousSubmodule σ R (m + 1)) ⧸ LinearMap.range (eulerHomogMap σ R m)

/-- Canonical $R$-linear quotient projection onto `PaperLib.MvPolynomial.EulerTangentModule`. -/
noncomputable def mkEulerTangentModule (σ R : Type*) [CommRing R] (m : ℕ) :
    (σ → homogeneousSubmodule σ R (m + 1)) →ₗ[R] EulerTangentModule σ R m :=
  (LinearMap.range (eulerHomogMap σ R m)).mkQ

/-- Pointwise evaluation of `PaperLib.MvPolynomial.mkEulerTangentModule` as `Submodule.Quotient.mk`.
-/
theorem mkEulerTangentModule_apply {σ R : Type*} [CommRing R] {m : ℕ}
    (f : σ → homogeneousSubmodule σ R (m + 1)) :
    mkEulerTangentModule σ R m f = Submodule.Quotient.mk f := by
  rfl

/-- Surjectivity of `PaperLib.MvPolynomial.mkEulerTangentModule`. -/
theorem mkEulerTangentModule_surjective (σ R : Type*) [CommRing R] (m : ℕ) :
    Function.Surjective (mkEulerTangentModule σ R m) :=
  Submodule.mkQ_surjective (LinearMap.range (eulerHomogMap σ R m))

/-- The quotient projection `PaperLib.MvPolynomial.mkEulerTangentModule` annihilates the image of
`PaperLib.MvPolynomial.eulerHomogMap`. -/
@[simp, grind =]
theorem mkEulerTangentModule_eulerHomogMap {σ R : Type*} [CommRing R] {m : ℕ}
    (g : homogeneousSubmodule σ R m) :
    mkEulerTangentModule σ R m (eulerHomogMap σ R m g) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨g, rfl⟩

/-- The kernel of `PaperLib.MvPolynomial.mkEulerTangentModule` equals the range of
`PaperLib.MvPolynomial.eulerHomogMap`. -/
@[simp]
theorem ker_mkEulerTangentModule (σ R : Type*) [CommRing R] (m : ℕ) :
    LinearMap.ker (mkEulerTangentModule σ R m) = LinearMap.range (eulerHomogMap σ R m) :=
  Submodule.ker_mkQ (LinearMap.range (eulerHomogMap σ R m))

/-- When the index set $\sigma$ is empty, `EulerTangentModule σ R m` is a subsingleton. -/
instance instSubsingletonEulerTangentModuleOfIsEmpty {σ R : Type*} [CommRing R] [IsEmpty σ]
    (m : ℕ) : Subsingleton (EulerTangentModule σ R m) :=
  (mkEulerTangentModule_surjective σ R m).subsingleton

/-- For a finite index set $\sigma$, `EulerTangentModule σ R m` is a finitely generated
$R$-module. -/
instance instModuleFiniteEulerTangentModule {σ R : Type*} [CommRing R] [Finite σ] (m : ℕ) :
    Module.Finite R (EulerTangentModule σ R m) :=
  Module.Finite.of_surjective (mkEulerTangentModule σ R m) (mkEulerTangentModule_surjective σ R m)

/-- Over any commutative ring $R$ and nonempty variable index set $\sigma$, the graded Euler
linear map `eulerHomogMap σ R m` is injective in every degree $m \in \mathbb{N}$. -/
theorem eulerHomogMap_injective {σ R : Type*} [CommRing R] [Nonempty σ] (m : ℕ) :
    Function.Injective (eulerHomogMap σ R m) := by
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  refine (injective_iff_map_eq_zero _).mpr fun g hg ↦ ?_
  have hi := congrArg (fun h ↦ ((h i₀ : homogeneousSubmodule σ R (m + 1)) :
    MvPolynomial σ R)) hg
  simp only [coe_eulerHomogMap_apply, Pi.zero_apply, ZeroMemClass.coe_zero] at hi
  exact Subtype.ext ((MvPolynomial.isRegular_X (R := R) (n := i₀)).left (by simpa using hi))

/-- Boundary contrast for empty $\sigma$: over any nontrivial commutative ring $R$,
`eulerHomogMap σ R 0` is **not** injective when `[IsEmpty σ]`, because $A_0(\emptyset, R) \cong R$
is nontrivial while the target $\emptyset \to A_1(\emptyset, R)$ is a subsingleton. -/
theorem not_injective_eulerHomogMap_zero_of_isEmpty {σ R : Type*} [CommRing R] [Nontrivial R]
    [IsEmpty σ] :
    ¬ Function.Injective (eulerHomogMap σ R 0) := by
  intro hinj
  have h01 : (0 : homogeneousSubmodule σ R 0) = ⟨1, isHomogeneous_one σ R⟩ :=
    hinj (Subsingleton.elim _ _)
  exact zero_ne_one (congrArg Subtype.val h01)

end EulerTangentModuleRing

section EulerTangentModuleField

variable {σ K : Type*} [Field K] [Fintype σ]

/-- Explicit natural-subtraction guard: for a nonempty finite index set $\sigma$, the dimension
`(Fintype.card σ).multichoose m` of the source of `eulerHomogMap` never exceeds the dimension
`Fintype.card σ * (Fintype.card σ).multichoose (m + 1)` of its target. -/
theorem multichoose_card_le_card_mul_multichoose_succ [Nonempty σ] (m : ℕ) :
    (Fintype.card σ).multichoose m ≤
      Fintype.card σ * (Fintype.card σ).multichoose (m + 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := σ)).ne'
  rw [hn, Nat.multichoose_succ_succ]
  calc (n + 1).multichoose m
      ≤ n.multichoose (m + 1) + (n + 1).multichoose m := Nat.le_add_left _ _
    _ = 1 * (n.multichoose (m + 1) + (n + 1).multichoose m) := (one_mul _).symm
    _ ≤ (n + 1) * (n.multichoose (m + 1) + (n + 1).multichoose m) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos n)

/-- **Exact dimension of twisted Euler tangent modules (multichoose form)**: over a field $K$ and a
finite nonempty index set $\sigma$,
$\dim_K \mathrm{ET}_m(\sigma, K) = |\sigma| \cdot |\sigma|.\mathrm{multichoose}(m + 1) -
|\sigma|.\mathrm{multichoose}(m)$. -/
theorem finrank_eulerTangentModule [Nonempty σ] (m : ℕ) :
    Module.finrank K (EulerTangentModule σ K m) =
      Fintype.card σ * (Fintype.card σ).multichoose (m + 1) -
        (Fintype.card σ).multichoose m := by
  have hquot : Module.finrank K (EulerTangentModule σ K m) +
      Module.finrank K (LinearMap.range (eulerHomogMap σ K m)) =
      Module.finrank K (σ → homogeneousSubmodule σ K (m + 1)) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range (eulerHomogMap σ K m))
  rw [LinearMap.finrank_range_of_inj (eulerHomogMap_injective m),
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose] at hquot
  omega

/-- **Exact dimension of twisted Euler tangent modules (binomial coefficient form)**: for a finite
nonempty index set $\sigma$ of cardinality $N = |\sigma| \ge 1$,
$\dim_K \mathrm{ET}_m(\sigma, K) = N \binom{N + m}{m + 1} - \binom{N + m - 1}{m}$. -/
theorem finrank_eulerTangentModule_eq_choose [Nonempty σ] (m : ℕ) :
    Module.finrank K (EulerTangentModule σ K m) =
      Fintype.card σ * (Fintype.card σ + m).choose (m + 1) -
        (Fintype.card σ + m - 1).choose m := by
  rw [finrank_eulerTangentModule, Nat.multichoose_eq, Nat.multichoose_eq,
    show Fintype.card σ + (m + 1) - 1 = Fintype.card σ + m by omega]

/-- Degree-$0$ specialization (`|σ| = n + 1`): $\dim_K \mathrm{ET}_0(\sigma, K) = (n + 1)^2 - 1$,
matching $\dim_K \mathfrak{pgl}_{n + 1}(K) = h^0(\mathbb{P}^n_K, \mathcal{T}_{\mathbb{P}^n_K})$. -/
theorem finrank_eulerTangentModule_zero {n : ℕ} (hN : Fintype.card σ = n + 1) :
    Module.finrank K (EulerTangentModule σ K 0) = (n + 1) ^ 2 - 1 := by
  have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  rw [finrank_eulerTangentModule, hN, Nat.multichoose_one_right, Nat.multichoose_zero_right, sq]

/-- Factored degree-$0$ specialization (`|σ| = n + 1`):
$\dim_K \mathrm{ET}_0(\sigma, K) = n(n + 2)$. -/
theorem finrank_eulerTangentModule_zero_eq_mul {n : ℕ} (hN : Fintype.card σ = n + 1) :
    Module.finrank K (EulerTangentModule σ K 0) = n * (n + 2) := by
  rw [finrank_eulerTangentModule_zero hN]
  have hsq : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
  omega

end EulerTangentModuleField

end PaperLib.MvPolynomial
