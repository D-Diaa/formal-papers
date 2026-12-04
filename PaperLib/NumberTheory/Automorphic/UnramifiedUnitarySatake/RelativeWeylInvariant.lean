module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Hyperoctahedral Relative Weyl Group and the Chevalley–Satake Polynomial Isomorphism
For a quasi-split unitary group of relative rank $r$ over a non-archimedean local field, the
relative Weyl group $W_0(r)$ acting on the cocharacter lattice $X_*(A) \cong \mathbb{Z}^r$ of a
maximal split torus $A$ is the hyperoctahedral group
$W_0(r) = (\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$ of signed permutations (type $BC_r / C_r$,
Cartier 1979, §§3.3, 4.1–4.2, Goldberg 1994, §2). Over any commutative ring $R$, we develop:
* **Split torus cocharacter lattice and multivariate Laurent algebra**: `CocharLattice r`,
  `TorusLaurent r R`, coordinate generators `coordX k` and `coordXInv k`, and the universal
  evaluation equivalence `torusLaurentUniversalEquiv`.
* **Hyperoctahedral relative Weyl group and dominant cocharacter chamber**: concrete signed
  permutation group `HyperoctahedralWeyl r` of order $2^r r!$, its faithful distributive action on
  `CocharLattice r`, the induced $R$-algebra automorphisms `weylAlgEquiv`, the invariant
  subalgebras `weylInvariantSubalgebra`, `signInvariantSubalgebra`, and `permInvariantSubalgebra`,
  and the canonical bijection `weylOrbitDominantEquiv` with the dominant chamber `IsDominantCochar`.
* **Univariate Joukowsky–Chebyshev and rank-$r$ Chevalley–Satake polynomial isomorphisms**:
  Lucas–Vieta symmetric power polynomials `lucasPoly` and `symmBasisPoly`, the rank-$r$ sign-flip
  invariant isomorphism `symmCoordEquiv`, the full Chevalley–Satake isomorphism
  `chevalleySatakeEquiv : MvPolynomial (Fin r) R ≃ₐ[R] weylInvariantSubalgebra r R` sending $X_j$
  to $e_{j+1}(X_0 + X_0^{-1}, \dots, X_{r-1} + X_{r-1}^{-1})$, and the univariate self-reciprocal
  isomorphisms `joukowskyTorusEquiv` and `joukowskyLaurentEquiv`.
* **Dominant orbit sums, low-rank witnesses, and semidirect sharpness**: distinct-orbit sums
  `orbitSum`, finite dominant-orbit decomposition of $W_0(r)$-invariants, explicit evaluations in
  ranks $r = 1, 2, 3$ over $\mathbb{Z}$, and strict inclusions demonstrating that neither $S_r$
  invariance nor $(\mathbb{Z}/2\mathbb{Z})^r$ sign-flip invariance suffices alone.

## Main declarations
- `CocharLattice`, `TorusLaurent`, `coordX`, `coordXInv`, `torusLaurentUniversalEquiv`
- `HyperoctahedralWeyl`, `card_hyperoctahedralWeyl`, `weylAlgEquiv`, `weylInvariantSubalgebra`,
  `dominantRep`, `existsUnique_dominant_in_orbit`, `weylOrbitDominantEquiv`
- `symmCoord`, `symmCoordEquiv`, `chevalleySatakeEquiv`, `joukowskyTorusEquiv`,
  `joukowskyLaurentEquiv`, `orbitSum`, `weylInvariantSubalgebra_lt_permInvariantSubalgebra`,
  `weylInvariantSubalgebra_lt_signInvariantSubalgebra`
-/

@[expose] public section

namespace UnramifiedUnitarySatake.RelativeWeylInvariant

/-! ### Cocharacter lattice and multivariate torus Laurent algebra -/

/-- Cocharacter lattice $X_*(A) = \mathbb{Z}^r$ of a rank-$r$ split torus. -/
abbrev CocharLattice (r : ℕ) : Type := Fin r → ℤ
/-- Standard $k$-th basis cocharacter $e_k \in \mathbb{Z}^r$. -/
def basisCochar {r : ℕ} (k : Fin r) : CocharLattice r := Pi.single k 1
/-- Value of `basisCochar k` at its own coordinate `k`. -/
@[simp] theorem basisCochar_self {r : ℕ} (k : Fin r) : basisCochar k k = 1 := by
  rw [basisCochar, Pi.single_eq_same]
/-- Vanishing of `basisCochar k` away from coordinate `k`. -/
theorem basisCochar_of_ne {r : ℕ} {k j : Fin r} (h : j ≠ k) : basisCochar k j = 0 := by
  rw [basisCochar, Pi.single_eq_of_ne h]
/-- Expansion of any cocharacter $\mu \in \mathbb{Z}^r$ in the standard basis `basisCochar`. -/
theorem eq_sum_zsmul_basisCochar {r : ℕ} (μ : CocharLattice r) :
    μ = ∑ k : Fin r, μ k • basisCochar k := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Pi.smul_apply, basisCochar_self, smul_eq_mul, mul_one]
  · intro k _ hki
    rw [Pi.smul_apply, basisCochar_of_ne hki.symm, smul_eq_mul, mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
/-- Multivariate torus Laurent algebra $\mathcal{L}_r(R) = R[X_*(A)]$ over $R$. -/
abbrev TorusLaurent (r : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (Multiplicative (Fin r → ℤ))
/-- Monomial $c X^\mu$ in `TorusLaurent r R` attached to $\mu \in \mathbb{Z}^r$ and $c \in R$. -/
noncomputable def laurentMonomial {r : ℕ} (R : Type*) [CommRing R] (μ : CocharLattice r) (c : R) :
    TorusLaurent r R :=
  MonoidAlgebra.single (Multiplicative.ofAdd μ) c
/-- Pure character basis element $X^\mu \in \mathcal{L}_r(R)$ for $\mu \in \mathbb{Z}^r$. -/
noncomputable def laurentBasis {r : ℕ} (R : Type*) [CommRing R] (μ : CocharLattice r) :
    TorusLaurent r R :=
  laurentMonomial R μ 1
/-- Coefficient of `laurentBasis R μ` at any $\nu \in \mathbb{Z}^r$. -/
theorem coeff_laurentBasis {r : ℕ} (R : Type*) [CommRing R] (μ ν : CocharLattice r) :
    (laurentBasis R μ).coeff (Multiplicative.ofAdd ν) = if μ = ν then 1 else 0 := by
  rw [laurentBasis, laurentMonomial, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : μ = ν
  · subst h
    simp
  · have hne : Multiplicative.ofAdd μ ≠ Multiplicative.ofAdd ν :=
      fun hc ↦ h (Multiplicative.ofAdd.injective hc)
    simp [h, hne]
/-- The zero cocharacter maps to the multiplicative identity $1 \in \mathcal{L}_r(R)$. -/
@[simp] theorem laurentBasis_zero (r : ℕ) (R : Type*) [CommRing R] :
    laurentBasis R (0 : CocharLattice r) = 1 := rfl
/-- Multiplicativity $X^{\mu + \nu} = X^\mu X^\nu$ of torus basis elements. -/
theorem laurentBasis_add {r : ℕ} (R : Type*) [CommRing R] (μ ν : CocharLattice r) :
    laurentBasis R (μ + ν) = laurentBasis R μ * laurentBasis R ν := by
  simp only [laurentBasis, laurentMonomial, ofAdd_add, MonoidAlgebra.single_mul_single, mul_one]
/-- Left inverse relation $X^{-\mu} X^\mu = 1$ in `TorusLaurent r R`. -/
@[simp] theorem laurentBasis_neg_mul_self {r : ℕ} (R : Type*) [CommRing R] (μ : CocharLattice r) :
    laurentBasis R (-μ) * laurentBasis R μ = 1 := by
  rw [← laurentBasis_add, neg_add_cancel, laurentBasis_zero]
/-- Right inverse relation $X^\mu X^{-\mu} = 1$ in `TorusLaurent r R`. -/
@[simp] theorem laurentBasis_mul_neg_self {r : ℕ} (R : Type*) [CommRing R] (μ : CocharLattice r) :
    laurentBasis R μ * laurentBasis R (-μ) = 1 := by
  rw [← laurentBasis_add, add_neg_cancel, laurentBasis_zero]
/-- Every pure character $X^\mu$ as an explicit unit in `(TorusLaurent r R)ˣ`. -/
noncomputable def laurentBasisUnit {r : ℕ} (R : Type*) [CommRing R] (μ : CocharLattice r) :
    (TorusLaurent r R)ˣ :=
  ⟨laurentBasis R μ, laurentBasis R (-μ), laurentBasis_mul_neg_self R μ,
    laurentBasis_neg_mul_self R μ⟩
/-- Natural-number powers of `laurentBasis R μ`. -/
theorem laurentBasis_pow {r : ℕ} (R : Type*) [CommRing R] (μ : CocharLattice r) (n : ℕ) :
    laurentBasis R μ ^ n = laurentBasis R (n • μ) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, laurentBasis_zero]
  | succ m ih => rw [pow_succ, ih, succ_nsmul, laurentBasis_add]
/-- Integer powers of `laurentBasisUnit R μ` realize `laurentBasis R (n • μ)`. -/
theorem val_laurentBasisUnit_zpow {r : ℕ} (R : Type*) [CommRing R] (μ : CocharLattice r)
    (n : ℤ) :
    (((laurentBasisUnit R μ ^ n : (TorusLaurent r R)ˣ)) : TorusLaurent r R) =
      laurentBasis R (n • μ) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, natCast_zsmul]
    exact laurentBasis_pow R μ m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    change laurentBasis R (-μ) ^ (m + 1) = laurentBasis R (Int.negSucc m • μ)
    rw [laurentBasis_pow, negSucc_zsmul, smul_neg]
/-- $k$-th positive coordinate generator $X_k \in \mathcal{L}_r(R)$. -/
noncomputable def coordX {r : ℕ} {R : Type*} [CommRing R] (k : Fin r) : TorusLaurent r R :=
  laurentBasis R (basisCochar k)
/-- $k$-th inverse coordinate generator $X_k^{-1} \in \mathcal{L}_r(R)$. -/
noncomputable def coordXInv {r : ℕ} {R : Type*} [CommRing R] (k : Fin r) : TorusLaurent r R :=
  laurentBasis R (-basisCochar k)
/-- Defining relation $X_k X_k^{-1} = 1$ in `TorusLaurent r R`. -/
@[simp] theorem coordX_mul_coordXInv {r : ℕ} {R : Type*} [CommRing R] (k : Fin r) :
    (coordX k : TorusLaurent r R) * coordXInv k = 1 :=
  laurentBasis_mul_neg_self R (basisCochar k)
/-- Defining relation $X_k^{-1} X_k = 1$ in `TorusLaurent r R`. -/
@[simp] theorem coordXInv_mul_coordX {r : ℕ} {R : Type*} [CommRing R] (k : Fin r) :
    (coordXInv k : TorusLaurent r R) * coordX k = 1 :=
  laurentBasis_neg_mul_self R (basisCochar k)
/-- $k$-th coordinate generator packaged as a unit in `(TorusLaurent r R)ˣ`. -/
noncomputable def coordXUnit {r : ℕ} (R : Type*) [CommRing R] (k : Fin r) :
    (TorusLaurent r R)ˣ :=
  laurentBasisUnit R (basisCochar k)
/-- Multiplicative factorization $X^\mu = \prod_{k=0}^{r-1} X_k^{\mu_k}$ in `TorusLaurent r R`. -/
theorem laurentBasis_eq_prod_coordXUnit_zpow {r : ℕ} (R : Type*) [CommRing R]
    (μ : CocharLattice r) :
    laurentBasis R μ =
      ∏ k : Fin r, (((coordXUnit R k ^ (μ k) : (TorusLaurent r R)ˣ)) : TorusLaurent r R) := by
  have hsum : ∀ s : Finset (Fin r), laurentBasis R (∑ k ∈ s, μ k • basisCochar k) =
      ∏ k ∈ s, (((coordXUnit R k ^ (μ k) : (TorusLaurent r R)ˣ)) : TorusLaurent r R) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, laurentBasis_zero]
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.prod_cons, laurentBasis_add, ih, coordXUnit,
        val_laurentBasisUnit_zpow]
  conv_lhs => rw [eq_sum_zsmul_basisCochar μ]
  exact hsum Finset.univ
/-- Monoid homomorphism $\mathrm{Multiplicative}(\mathbb{Z}^r) \to S$ sending $\mu$ to
$\prod_k u_k^{\mu_k}$ for a tuple of units $u : \mathrm{Fin}\,r \to S^\times$. -/
def cocharMonoidHom {r : ℕ} {S : Type*} [CommRing S] (u : Fin r → Sˣ) :
    Multiplicative (Fin r → ℤ) →* S where
  toFun m := ∏ k : Fin r, (((u k ^ (Multiplicative.toAdd m k) : Sˣ)) : S)
  map_one' := by simp [toAdd_one]
  map_mul' m₁ m₂ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul]
/-- Universal Laurent $R$-algebra evaluation sending $X_k \mapsto u_k$ and
$X_k^{-1} \mapsto u_k^{-1}$ for any commutative $R$-algebra $S$ and units $u$. -/
noncomputable def evalTorusLaurent {r : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (u : Fin r → Sˣ) : TorusLaurent r R →ₐ[R] S :=
  MonoidAlgebra.lift R S (Multiplicative (Fin r → ℤ)) (cocharMonoidHom u)
/-- Evaluation of `evalTorusLaurent u` on any pure basis character $X^\mu$. -/
theorem evalTorusLaurent_laurentBasis {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (u : Fin r → Sˣ) (μ : CocharLattice r) :
    evalTorusLaurent (R := R) u (laurentBasis R μ) =
      ∏ k : Fin r, (((u k ^ (μ k) : Sˣ)) : S) := by
  simp [evalTorusLaurent, laurentBasis, laurentMonomial, cocharMonoidHom]
/-- Evaluation of `evalTorusLaurent u` at the $k$-th coordinate generator `coordX k`. -/
@[simp] theorem evalTorusLaurent_coordX {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (u : Fin r → Sˣ) (k : Fin r) :
    evalTorusLaurent (R := R) u (coordX k) = (u k : S) := by
  rw [coordX, evalTorusLaurent_laurentBasis, Finset.prod_eq_single k]
  · rw [basisCochar_self, zpow_one]
  · exact fun j _ hjk ↦ by rw [basisCochar_of_ne hjk, zpow_zero, Units.val_one]
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ k))
/-- Evaluation of `evalTorusLaurent u` at the $k$-th inverse generator `coordXInv k`. -/
@[simp] theorem evalTorusLaurent_coordXInv {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (u : Fin r → Sˣ) (k : Fin r) :
    evalTorusLaurent (R := R) u (coordXInv k) = (((u k)⁻¹ : Sˣ) : S) := by
  rw [coordXInv, evalTorusLaurent_laurentBasis, Finset.prod_eq_single k]
  · rw [Pi.neg_apply, basisCochar_self, zpow_neg_one]
  · exact fun j _ hjk ↦ by rw [Pi.neg_apply, basisCochar_of_ne hjk, neg_zero, zpow_zero,
      Units.val_one]
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ k))
private theorem algHom_apply_coordXUnit_zpow {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (φ : TorusLaurent r R →ₐ[R] S) (u : Fin r → Sˣ)
    (h : ∀ k : Fin r, φ (coordX k) = (u k : S)) (k : Fin r) (n : ℤ) :
    φ (((coordXUnit R k ^ n : (TorusLaurent r R)ˣ) : TorusLaurent r R)) =
      (((u k ^ n : Sˣ)) : S) := by
  have hinv : φ (coordXInv k) = (((u k)⁻¹ : Sˣ) : S) := by
    have hmul : (u k : S) * φ (coordXInv k) = 1 := by
      rw [← h k, ← map_mul, coordX_mul_coordXInv, map_one]
    calc
      φ (coordXInv k) = (((u k)⁻¹ : Sˣ) : S) * ((u k : S) * φ (coordXInv k)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (((u k)⁻¹ : Sˣ) : S) := by rw [hmul, mul_one]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, map_pow]
    exact congrArg (· ^ m) (h k)
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, map_pow]
    exact congrArg (· ^ (m + 1)) hinv
/-- Any $R$-algebra homomorphism $\varphi : \mathcal{L}_r(R) \to S$ is uniquely determined by its
values on `coordX k`. -/
theorem evalTorusLaurent_unique {r : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {φ : TorusLaurent r R →ₐ[R] S} {u : Fin r → Sˣ}
    (h : ∀ k : Fin r, φ (coordX k) = (u k : S)) :
    φ = evalTorusLaurent u := by
  refine MonoidAlgebra.algHom_ext (fun m ↦ ?_) ?_
  · let μ : CocharLattice r := Multiplicative.toAdd m
    change φ (laurentBasis R μ) = evalTorusLaurent u (laurentBasis R μ)
    rw [laurentBasis_eq_prod_coordXUnit_zpow R μ, map_prod, map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [algHom_apply_coordXUnit_zpow φ u h k (μ k)]
    exact (algHom_apply_coordXUnit_zpow (evalTorusLaurent u) u
      (evalTorusLaurent_coordX u) k (μ k)).symm
  · apply AlgHom.ext
    intro a
    exact (φ.commutes a).trans ((evalTorusLaurent u).commutes a).symm
/-- Universal property of `TorusLaurent r R`: $R$-algebra homomorphisms $\mathcal{L}_r(R) \to S$
stand in canonical bijection with $r$-tuples of units in $S^\times$. -/
noncomputable def torusLaurentUniversalEquiv (r : ℕ) (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] : (Fin r → Sˣ) ≃ (TorusLaurent r R →ₐ[R] S) where
  toFun := evalTorusLaurent
  invFun φ k := ⟨φ (coordX k), φ (coordXInv k),
    by rw [← map_mul, coordX_mul_coordXInv, map_one],
    by rw [← map_mul, coordXInv_mul_coordX, map_one]⟩
  left_inv u := funext fun k ↦ Units.ext (evalTorusLaurent_coordX u k)
  right_inv φ := (evalTorusLaurent_unique fun _ ↦ rfl).symm

/-! ### Hyperoctahedral relative Weyl group $W_0(r) = (\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$ -/

/-- Concrete hyperoctahedral relative Weyl group $W_0(r) = (\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$
of signed permutations on `Fin r` (type $BC_r / C_r$). -/
@[ext]
structure HyperoctahedralWeyl (r : ℕ) where
  /-- Underlying coordinate permutation in $S_r$. -/
  perm : Equiv.Perm (Fin r)
  /-- Coordinate sign-flip vector in $(\mathrm{Fin}\,r \to \mathrm{Bool})$. -/
  signs : Fin r → Bool
  deriving DecidableEq
/-- Identity element of `HyperoctahedralWeyl r`. -/
instance (r : ℕ) : One (HyperoctahedralWeyl r) := ⟨⟨1, fun _ ↦ false⟩⟩
/-- Semidirect product multiplication on `HyperoctahedralWeyl r`. -/
instance (r : ℕ) : Mul (HyperoctahedralWeyl r) :=
  ⟨fun w₁ w₂ ↦ ⟨w₁.perm * w₂.perm, fun i ↦ Bool.xor (w₁.signs i) (w₂.signs (w₁.perm⁻¹ i))⟩⟩
/-- Inversion in the semidirect product `HyperoctahedralWeyl r`. -/
instance (r : ℕ) : Inv (HyperoctahedralWeyl r) := ⟨fun w ↦ ⟨w.perm⁻¹, fun i ↦ w.signs (w.perm i)⟩⟩
/-- Permutation component of $1 \in W_0(r)$. -/
@[simp] theorem one_perm (r : ℕ) : (1 : HyperoctahedralWeyl r).perm = 1 := rfl
/-- Sign component of $1 \in W_0(r)$. -/
@[simp] theorem one_signs (r : ℕ) (i : Fin r) : (1 : HyperoctahedralWeyl r).signs i = false := rfl
/-- Permutation component of a product in $W_0(r)$. -/
@[simp] theorem mul_perm {r : ℕ} (w₁ w₂ : HyperoctahedralWeyl r) :
    (w₁ * w₂).perm = w₁.perm * w₂.perm := rfl
/-- Sign component of a product in $W_0(r)$. -/
@[simp] theorem mul_signs {r : ℕ} (w₁ w₂ : HyperoctahedralWeyl r) (i : Fin r) :
    (w₁ * w₂).signs i = Bool.xor (w₁.signs i) (w₂.signs (w₁.perm⁻¹ i)) := rfl
/-- Permutation component of an inverse in $W_0(r)$. -/
@[simp] theorem inv_perm {r : ℕ} (w : HyperoctahedralWeyl r) : w⁻¹.perm = w.perm⁻¹ := rfl
/-- Sign component of an inverse in $W_0(r)$. -/
@[simp] theorem inv_signs {r : ℕ} (w : HyperoctahedralWeyl r) (i : Fin r) :
    w⁻¹.signs i = w.signs (w.perm i) := rfl
/-- Group structure on the hyperoctahedral relative Weyl group $W_0(r)$. -/
instance (r : ℕ) : Group (HyperoctahedralWeyl r) where
  mul_assoc w₁ w₂ w₃ :=
    HyperoctahedralWeyl.ext (mul_assoc w₁.perm w₂.perm w₃.perm) (funext fun _ ↦ by
      simp [mul_inv_rev])
  one_mul w := HyperoctahedralWeyl.ext (one_mul w.perm) (funext fun _ ↦ by simp)
  mul_one w := HyperoctahedralWeyl.ext (mul_one w.perm) (funext fun _ ↦ by simp)
  inv_mul_cancel w := HyperoctahedralWeyl.ext (inv_mul_cancel w.perm) (funext fun _ ↦ by simp)
/-- Underlying set-level decomposition of `HyperoctahedralWeyl r` as
$(\mathrm{Fin}\,r \to \mathrm{Bool}) \times \mathrm{Perm}(\mathrm{Fin}\,r)$. -/
def hyperoctahedralEquivProd (r : ℕ) :
    HyperoctahedralWeyl r ≃ (Fin r → Bool) × Equiv.Perm (Fin r) :=
  ⟨fun w ↦ (w.signs, w.perm), fun p ↦ ⟨p.2, p.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Finite group instance on `HyperoctahedralWeyl r`. -/
instance (r : ℕ) : Fintype (HyperoctahedralWeyl r) :=
  Fintype.ofEquiv ((Fin r → Bool) × Equiv.Perm (Fin r)) (hyperoctahedralEquivProd r).symm
/-- Order formula $|W_0(r)| = 2^r r!$ for the hyperoctahedral Weyl group. -/
theorem card_hyperoctahedralWeyl (r : ℕ) :
    Fintype.card (HyperoctahedralWeyl r) = 2 ^ r * Nat.factorial r := by
  rw [Fintype.card_congr (hyperoctahedralEquivProd r), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]
/-- Canonical monomorphism $S_r \hookrightarrow W_0(r)$ embedding pure coordinate permutations. -/
def ofPerm {r : ℕ} : Equiv.Perm (Fin r) →* HyperoctahedralWeyl r where
  toFun σ := ⟨σ, fun _ ↦ false⟩
  map_one' := rfl
  map_mul' _ _ := HyperoctahedralWeyl.ext rfl (funext fun _ ↦ by simp)
/-- Canonical quotient homomorphism $W_0(r) \twoheadrightarrow S_r$ forgetting signs. -/
def permHom (r : ℕ) : HyperoctahedralWeyl r →* Equiv.Perm (Fin r) where
  toFun := HyperoctahedralWeyl.perm
  map_one' := rfl
  map_mul' _ _ := rfl
/-- Pure sign-flip element in $W_0(r)$ for $\varepsilon : \mathrm{Fin}\,r \to \mathrm{Bool}$. -/
def ofSigns {r : ℕ} (ε : Fin r → Bool) : HyperoctahedralWeyl r := ⟨1, ε⟩
/-- Multiplication of pure sign-flip elements corresponds to componentwise Boolean XOR. -/
theorem ofSigns_mul {r : ℕ} (ε₁ ε₂ : Fin r → Bool) :
    ofSigns ε₁ * ofSigns ε₂ = ofSigns (fun i ↦ Bool.xor (ε₁ i) (ε₂ i)) :=
  HyperoctahedralWeyl.ext (one_mul _) (funext fun _ ↦ by simp [ofSigns])
/-- Every pure sign-flip element is an involution in $W_0(r)$. -/
@[simp] theorem ofSigns_inv {r : ℕ} (ε : Fin r → Bool) : (ofSigns ε)⁻¹ = ofSigns ε :=
  HyperoctahedralWeyl.ext inv_one (funext fun _ ↦ by simp [ofSigns])
/-- Simple root reflection flipping only the $k$-th coordinate sign. -/
def coordSignFlip {r : ℕ} (k : Fin r) : HyperoctahedralWeyl r :=
  ofSigns (fun i ↦ decide (i = k))
/-- Semidirect product factorization `w = ofSigns w.signs * ofPerm w.perm` in $W_0(r)$. -/
theorem eq_ofSigns_mul_ofPerm {r : ℕ} (w : HyperoctahedralWeyl r) :
    w = ofSigns w.signs * ofPerm w.perm :=
  HyperoctahedralWeyl.ext (by simp [ofSigns, ofPerm]) (funext fun _ ↦ by simp [ofSigns, ofPerm])
private theorem cond_cond_neg (b₁ b₂ : Bool) (x : ℤ) :
    cond b₁ (-cond b₂ (-x) x) (cond b₂ (-x) x) = cond (Bool.xor b₁ b₂) (-x) x := by
  match b₁, b₂ with
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => simp
/-- Signed permutation action of `HyperoctahedralWeyl r` on `Fin r → ℤ`. -/
instance (r : ℕ) : SMul (HyperoctahedralWeyl r) (Fin r → ℤ) where
  smul w μ i := cond (w.signs i) (-μ (w.perm⁻¹ i)) (μ (w.perm⁻¹ i))
/-- Coordinate formula for the action of $W_0(r)$ on $\mathbb{Z}^r$. -/
@[simp] theorem smul_apply {r : ℕ} (w : HyperoctahedralWeyl r) (μ : Fin r → ℤ) (i : Fin r) :
    (w • μ) i = cond (w.signs i) (-μ (w.perm⁻¹ i)) (μ (w.perm⁻¹ i)) := rfl
/-- Distributive left action of `HyperoctahedralWeyl r` on the additive group `Fin r → ℤ`. -/
instance (r : ℕ) : DistribMulAction (HyperoctahedralWeyl r) (Fin r → ℤ) where
  one_smul μ := funext fun _ ↦ by simp
  mul_smul w₁ w₂ μ := funext fun i ↦ by
    rw [smul_apply, smul_apply, smul_apply, mul_perm, mul_signs, mul_inv_rev,
      Equiv.Perm.coe_mul, Function.comp_apply, cond_cond_neg]
  smul_zero w := funext fun i ↦ by
    rw [smul_apply, Pi.zero_apply]
    cases w.signs i
    · rfl
    · simp
  smul_add w μ ν := funext fun i ↦ by
    rw [Pi.add_apply, smul_apply, smul_apply, smul_apply, Pi.add_apply]
    cases w.signs i
    · rfl
    · exact neg_add _ _
/-- Pure permutations permute standard basis cocharacters covariantly:
$\mathrm{ofPerm}\,\sigma \bullet e_k = e_{\sigma(k)}$. -/
theorem ofPerm_smul_basisCochar {r : ℕ} (σ : Equiv.Perm (Fin r)) (k : Fin r) :
    ofPerm σ • basisCochar k = basisCochar (σ k) := by
  funext i
  rw [smul_apply]
  change cond false (-basisCochar k (σ.symm i)) (basisCochar k (σ.symm i)) = basisCochar (σ k) i
  rw [Bool.cond_false]
  by_cases hi : i = σ k
  · subst hi
    rw [Equiv.symm_apply_apply, basisCochar_self, basisCochar_self]
  · have hne : σ.symm i ≠ k := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
    rw [basisCochar_of_ne hne, basisCochar_of_ne hi]
/-- Pure sign flips negate or fix `basisCochar k` according to $\varepsilon(k)$. -/
theorem ofSigns_smul_basisCochar {r : ℕ} (ε : Fin r → Bool) (k : Fin r) :
    ofSigns ε • basisCochar k = cond (ε k) (-basisCochar k) (basisCochar k) := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp only [smul_apply, ofSigns, inv_one, Equiv.Perm.coe_one, id_eq]
    cases ε i
    · rfl
    · rfl
  · have h0 : basisCochar k i = 0 := basisCochar_of_ne hik
    simp only [smul_apply, ofSigns, inv_one, Equiv.Perm.coe_one, id_eq, h0, neg_zero]
    cases ε i
    · cases ε k
      · simp [h0]
      · simp [h0]
    · cases ε k
      · simp [h0]
      · simp [h0]
/-- Characterization of triviality in $W_0(r)$ via its action on $\mathbb{Z}^r$. -/
theorem smul_eq_self_iff_eq_one {r : ℕ} (w : HyperoctahedralWeyl r) :
    (∀ μ : CocharLattice r, w • μ = μ) ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hperm_eq : ∀ j : Fin r, w.perm j = j := fun j ↦ by
      have hj := congr_fun (h (basisCochar j)) (w.perm j)
      have hj' : w.perm⁻¹ (w.perm j) = j := w.perm.symm_apply_apply j
      rw [smul_apply, hj', basisCochar_self] at hj
      have hne : basisCochar j (w.perm j) ≠ 0 := by
        rw [← hj]
        cases w.signs (w.perm j)
        · decide
        · decide
      exact Classical.byContradiction fun hjp ↦ hne (basisCochar_of_ne hjp)
    refine HyperoctahedralWeyl.ext (Equiv.ext hperm_eq) (funext fun k ↦ ?_)
    have hpinv : w.perm⁻¹ k = k := by
      have hk0 := congrArg (w.perm⁻¹ : Equiv.Perm (Fin r)) (hperm_eq k)
      have hk1 : w.perm⁻¹ (w.perm k) = k := w.perm.symm_apply_apply k
      exact (hk1 ▸ hk0).symm
    have hk := congr_fun (h (basisCochar k)) k
    rw [smul_apply, hpinv, basisCochar_self] at hk
    cases hs : w.signs k
    · rfl
    · rw [hs] at hk
      change (-1 : ℤ) = 1 at hk
      omega
  · rintro rfl μ
    exact one_smul _ μ
/-- Faithfulness of the signed permutation action of $W_0(r)$ on $\mathbb{Z}^r$. -/
instance (r : ℕ) : FaithfulSMul (HyperoctahedralWeyl r) (Fin r → ℤ) where
  eq_of_smul_eq_smul {w₁ w₂} h := inv_mul_eq_one.mp
    ((smul_eq_self_iff_eq_one (w₁⁻¹ * w₂)).mp fun μ ↦ by rw [mul_smul, ← h μ, inv_smul_smul])

/-! ### Weyl algebra automorphisms, invariant subalgebras, and dominant cocharacters -/

/-- Multiplicative automorphism of $\mathrm{Multiplicative}(\mathbb{Z}^r)$ from $w \in W_0(r)$. -/
def weylMulEquiv {r : ℕ} (w : HyperoctahedralWeyl r) :
    Multiplicative (Fin r → ℤ) ≃* Multiplicative (Fin r → ℤ) :=
  AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (Fin r → ℤ) w)
/-- $R$-algebra automorphism of `TorusLaurent r R` induced by $w \in W_0(r)$. -/
noncomputable def weylAlgEquiv {r : ℕ} {R : Type*} [CommRing R] (w : HyperoctahedralWeyl r) :
    TorusLaurent r R ≃ₐ[R] TorusLaurent r R :=
  MonoidAlgebra.domCongr R R (weylMulEquiv w)
/-- Identity Weyl element induces the identity algebra automorphism. -/
@[simp] theorem weylAlgEquiv_one (r : ℕ) (R : Type*) [CommRing R] :
    weylAlgEquiv (1 : HyperoctahedralWeyl r) = AlgEquiv.refl (A₁ := TorusLaurent r R) := by
  ext m
  simp [weylAlgEquiv, weylMulEquiv]
/-- Group action law `weylAlgEquiv (w₁ * w₂) f = weylAlgEquiv w₁ (weylAlgEquiv w₂ f)`. -/
theorem weylAlgEquiv_mul_apply {r : ℕ} {R : Type*} [CommRing R]
    (w₁ w₂ : HyperoctahedralWeyl r) (f : TorusLaurent r R) :
    weylAlgEquiv (w₁ * w₂) f = weylAlgEquiv w₁ (weylAlgEquiv w₂ f) := by
  have heq : weylMulEquiv (w₁ * w₂) = (weylMulEquiv w₂).trans (weylMulEquiv w₁) :=
    MulEquiv.ext fun m ↦ congrArg Multiplicative.ofAdd (mul_smul w₁ w₂ (Multiplicative.toAdd m))
  rw [weylAlgEquiv, heq, ← MonoidAlgebra.trans_domCongr_domCongr]
  rfl
/-- Group homomorphism $W_0(r) \to \mathrm{Aut}_{R\text{-}\mathrm{Alg}}(\mathcal{L}_r(R))$. -/
noncomputable def weylAlgAutHom (r : ℕ) (R : Type*) [CommRing R] :
    HyperoctahedralWeyl r →* (TorusLaurent r R ≃ₐ[R] TorusLaurent r R) where
  toFun := weylAlgEquiv
  map_one' := weylAlgEquiv_one r R
  map_mul' w₁ w₂ := AlgEquiv.ext fun f ↦ weylAlgEquiv_mul_apply w₁ w₂ f
/-- Action of `weylAlgEquiv w` on pure basis characters $X^\mu$. -/
@[simp] theorem weylAlgEquiv_laurentBasis {r : ℕ} {R : Type*} [CommRing R]
    (w : HyperoctahedralWeyl r) (μ : CocharLattice r) :
    weylAlgEquiv w (laurentBasis R μ) = laurentBasis R (w • μ) := by
  simp [weylAlgEquiv, weylMulEquiv, laurentBasis, laurentMonomial]
/-- Coefficient formula for `weylAlgEquiv w f` at $\mu \in \mathbb{Z}^r$. -/
theorem coeff_weylAlgEquiv {r : ℕ} {R : Type*} [CommRing R]
    (w : HyperoctahedralWeyl r) (f : TorusLaurent r R) (μ : CocharLattice r) :
    (weylAlgEquiv w f).coeff (Multiplicative.ofAdd μ) =
      f.coeff (Multiplicative.ofAdd (w⁻¹ • μ)) := by
  rw [weylAlgEquiv, MonoidAlgebra.coeff_domCongr]
  rfl
/-- Subalgebra $\mathcal{L}_r(R)^{W_0(r)}$ of $W_0(r)$-invariant torus Laurent polynomials. -/
noncomputable def weylInvariantSubalgebra (r : ℕ) (R : Type*) [CommRing R] :
    Subalgebra R (TorusLaurent r R) where
  carrier := {f : TorusLaurent r R | ∀ w : HyperoctahedralWeyl r, weylAlgEquiv w f = f}
  algebraMap_mem' c w := AlgEquiv.commutes (weylAlgEquiv w) c
  mul_mem' {a b} ha hb w := by rw [map_mul, ha w, hb w]
  add_mem' {a b} ha hb w := by rw [map_add, ha w, hb w]
/-- Membership criterion for `weylInvariantSubalgebra r R`. -/
@[simp] theorem mem_weylInvariantSubalgebra {r : ℕ} {R : Type*} [CommRing R]
    {f : TorusLaurent r R} :
    f ∈ weylInvariantSubalgebra r R ↔ ∀ w : HyperoctahedralWeyl r, weylAlgEquiv w f = f := Iff.rfl
/-- Subalgebra $\mathcal{L}_r(R)^{(\mathbb{Z}/2\mathbb{Z})^r}$ of coordinate sign-flip invariant
torus Laurent polynomials. -/
noncomputable def signInvariantSubalgebra (r : ℕ) (R : Type*) [CommRing R] :
    Subalgebra R (TorusLaurent r R) where
  carrier := {f : TorusLaurent r R | ∀ ε : Fin r → Bool, weylAlgEquiv (ofSigns ε) f = f}
  algebraMap_mem' c ε := AlgEquiv.commutes (weylAlgEquiv (ofSigns ε)) c
  mul_mem' {a b} ha hb ε := by rw [map_mul, ha ε, hb ε]
  add_mem' {a b} ha hb ε := by rw [map_add, ha ε, hb ε]
/-- Membership criterion for `signInvariantSubalgebra r R`. -/
@[simp] theorem mem_signInvariantSubalgebra {r : ℕ} {R : Type*} [CommRing R]
    {f : TorusLaurent r R} :
    f ∈ signInvariantSubalgebra r R ↔ ∀ ε : Fin r → Bool, weylAlgEquiv (ofSigns ε) f = f := Iff.rfl
/-- Subalgebra $\mathcal{L}_r(R)^{S_r}$ of permutation-symmetric torus Laurent polynomials. -/
noncomputable def permInvariantSubalgebra (r : ℕ) (R : Type*) [CommRing R] :
    Subalgebra R (TorusLaurent r R) where
  carrier := {f : TorusLaurent r R | ∀ σ : Equiv.Perm (Fin r), weylAlgEquiv (ofPerm σ) f = f}
  algebraMap_mem' c σ := AlgEquiv.commutes (weylAlgEquiv (ofPerm σ)) c
  mul_mem' {a b} ha hb σ := by rw [map_mul, ha σ, hb σ]
  add_mem' {a b} ha hb σ := by rw [map_add, ha σ, hb σ]
/-- Membership criterion for `permInvariantSubalgebra r R`. -/
@[simp] theorem mem_permInvariantSubalgebra {r : ℕ} {R : Type*} [CommRing R]
    {f : TorusLaurent r R} :
    f ∈ permInvariantSubalgebra r R ↔
      ∀ σ : Equiv.Perm (Fin r), weylAlgEquiv (ofPerm σ) f = f := Iff.rfl
/-- Semidirect intersection identity
$\mathcal{L}_r(R)^{W_0(r)} =
\mathcal{L}_r(R)^{(\mathbb{Z}/2\mathbb{Z})^r} \cap \mathcal{L}_r(R)^{S_r}$. -/
theorem weylInvariantSubalgebra_eq_inf (r : ℕ) (R : Type*) [CommRing R] :
    weylInvariantSubalgebra r R = signInvariantSubalgebra r R ⊓ permInvariantSubalgebra r R := by
  ext f
  rw [Algebra.mem_inf, mem_weylInvariantSubalgebra, mem_signInvariantSubalgebra,
    mem_permInvariantSubalgebra]
  exact ⟨fun hf ↦ ⟨fun ε ↦ hf (ofSigns ε), fun σ ↦ hf (ofPerm σ)⟩,
    fun ⟨hs, hp⟩ w ↦ by rw [eq_ofSigns_mul_ofPerm w, weylAlgEquiv_mul_apply, hp w.perm, hs w.signs]⟩
/-- Dominant cocharacter predicate $\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{r-1} \ge 0$
defining the positive Weyl chamber $X_*(A)^+$ of type $BC_r / C_r$. -/
def IsDominantCochar {r : ℕ} (μ : CocharLattice r) : Prop :=
  Antitone μ ∧ ∀ i : Fin r, 0 ≤ μ i
/-- Componentwise absolute value tuple $(|\mu_0|, \dots, |\mu_{r-1}|)$. -/
def absCochar {r : ℕ} (μ : CocharLattice r) : CocharLattice r := fun i ↦ |μ i|
/-- Canonical dominant representative `dominantRep μ` in the $W_0(r)$-orbit of $\mu$,
obtained by sorting $(|\mu_0|, \dots, |\mu_{r-1}|)$ in non-increasing order. -/
def dominantRep {r : ℕ} (μ : CocharLattice r) : CocharLattice r :=
  absCochar μ ∘ Tuple.sortDesc (absCochar μ)
/-- Explicit signed permutation carrying $\mu$ to `dominantRep μ`. -/
def dominantWeyl {r : ℕ} (μ : CocharLattice r) : HyperoctahedralWeyl r :=
  ⟨(Tuple.sortDesc (absCochar μ))⁻¹, fun i ↦ decide (μ (Tuple.sortDesc (absCochar μ) i) < 0)⟩
/-- `dominantRep μ` is non-increasing (`Antitone`). -/
theorem antitone_dominantRep {r : ℕ} (μ : CocharLattice r) : Antitone (dominantRep μ) :=
  Tuple.antitone_sortDesc (absCochar μ)
/-- Every coordinate of `dominantRep μ` is non-negative. -/
theorem dominantRep_nonneg {r : ℕ} (μ : CocharLattice r) (i : Fin r) : 0 ≤ dominantRep μ i :=
  abs_nonneg (μ (Tuple.sortDesc (absCochar μ) i))
/-- `dominantRep μ` always lies in the dominant chamber `IsDominantCochar`. -/
theorem isDominantCochar_dominantRep {r : ℕ} (μ : CocharLattice r) :
    IsDominantCochar (dominantRep μ) :=
  ⟨antitone_dominantRep μ, dominantRep_nonneg μ⟩
/-- `dominantWeyl μ` acts on $\mu$ to produce `dominantRep μ`. -/
theorem dominantWeyl_smul {r : ℕ} (μ : CocharLattice r) : dominantWeyl μ • μ = dominantRep μ := by
  funext i
  rw [smul_apply]
  let τ : Equiv.Perm (Fin r) := Tuple.sortDesc (absCochar μ)
  change cond (decide (μ (τ i) < 0)) (-μ ((τ⁻¹ : Equiv.Perm (Fin r))⁻¹ i))
    (μ ((τ⁻¹ : Equiv.Perm (Fin r))⁻¹ i)) = |μ (τ i)|
  rw [inv_inv]
  by_cases hneg : μ (τ i) < 0
  · rw [decide_eq_true hneg, Bool.cond_true, abs_of_neg hneg]
  · rw [decide_eq_false hneg, Bool.cond_false, abs_of_nonneg (not_lt.mp hneg)]
/-- $W_0(r)$-invariance of `dominantRep`: `dominantRep (w • μ) = dominantRep μ`. -/
@[simp] theorem dominantRep_smul {r : ℕ} (w : HyperoctahedralWeyl r) (μ : CocharLattice r) :
    dominantRep (w • μ) = dominantRep μ := by
  have habs : absCochar (w • μ) = absCochar μ ∘ (w.perm⁻¹ : Equiv.Perm (Fin r)) := funext fun i ↦ by
    simp only [absCochar, smul_apply, Function.comp_apply]
    cases w.signs i
    · rfl
    · exact abs_neg (μ (w.perm⁻¹ i))
  rw [dominantRep, habs]
  exact Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc
/-- Any already-dominant cocharacter equals its own `dominantRep`. -/
theorem dominantRep_eq_self_of_isDominantCochar {r : ℕ} {ν : CocharLattice r}
    (hν : IsDominantCochar ν) : dominantRep ν = ν := by
  have habs : absCochar ν = ν := funext fun i ↦ abs_of_nonneg (hν.2 i)
  rw [dominantRep, habs]
  have hid : Antitone (ν ∘ (1 : Equiv.Perm (Fin r))) := hν.1
  exact Tuple.unique_antitone (Tuple.antitone_sortDesc ν) hid
/-- Every cocharacter $\mu \in \mathbb{Z}^r$ contains a unique dominant representative in its
$W_0(r)$-orbit (Cartier 1979, §4.1). -/
theorem existsUnique_dominant_in_orbit {r : ℕ} (μ : CocharLattice r) :
    ∃! ν : CocharLattice r, IsDominantCochar ν ∧ ∃ w : HyperoctahedralWeyl r, w • μ = ν := by
  refine ⟨dominantRep μ, ⟨isDominantCochar_dominantRep μ, dominantWeyl μ, dominantWeyl_smul μ⟩, ?_⟩
  rintro ν ⟨hdom, w, rfl⟩
  rw [← dominantRep_eq_self_of_isDominantCochar hdom, dominantRep_smul]
/-- Canonical bijection $W_0(r) \backslash X_*(A) \xrightarrow{\sim} X_*(A)^+$ between
$W_0(r)$-orbits on $\mathbb{Z}^r$ and dominant cocharacters. -/
def weylOrbitDominantEquiv (r : ℕ) :
    MulAction.orbitRel.Quotient (HyperoctahedralWeyl r) (Fin r → ℤ) ≃
      {ν : CocharLattice r // IsDominantCochar ν} where
  toFun := Quotient.lift (fun μ ↦ ⟨dominantRep μ, isDominantCochar_dominantRep μ⟩)
    fun _ _ ⟨w, hw⟩ ↦ Subtype.ext (hw ▸ dominantRep_smul w _)
  invFun ν := Quotient.mk'' ν.1
  left_inv q := Quotient.inductionOn' q fun μ ↦
    Quotient.sound' ⟨dominantWeyl μ, dominantWeyl_smul μ⟩
  right_inv ν := Subtype.ext (dominantRep_eq_self_of_isDominantCochar ν.2)

/-! ### Rank-$r$ Chevalley–Satake and univariate Joukowsky–Chebyshev isomorphisms -/

/-- Lucas–Vieta polynomials $L_m(Y) \in R[Y]$ with $L_m(u + u^{-1}) = u^m + u^{-m}$. -/
noncomputable def lucasPoly (R : Type*) [CommRing R] : ℕ → Polynomial R
  | 0 => 2
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * lucasPoly R (m + 1) - lucasPoly R m
/-- Degree-two Lucas–Vieta polynomial $L_2(Y) = Y^2 - 2$. -/
theorem lucasPoly_two (R : Type*) [CommRing R] : lucasPoly R 2 = Polynomial.X ^ 2 - 2 := by
  change Polynomial.X * Polynomial.X - 2 = Polynomial.X ^ 2 - 2
  rw [sq]
/-- Degree-three Lucas–Vieta polynomial $L_3(Y) = Y^3 - 3 Y$. -/
theorem lucasPoly_three (R : Type*) [CommRing R] :
    lucasPoly R 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
  change Polynomial.X * (Polynomial.X * Polynomial.X - 2) - Polynomial.X =
    Polynomial.X ^ 3 - 3 * Polynomial.X
  ring
/-- Universal Chebyshev–Vieta identity $L_m(u + v) = u^m + v^m$ whenever $u v = 1$. -/
theorem aeval_add_lucasPoly_of_mul_eq_one {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {u v : A} (huv : u * v = 1) (m : ℕ) :
    Polynomial.aeval (u + v) (lucasPoly R m) = u ^ m + v ^ m := by
  have hpair : ∀ n : ℕ, Polynomial.aeval (u + v) (lucasPoly R n) = u ^ n + v ^ n ∧
      Polynomial.aeval (u + v) (lucasPoly R (n + 1)) = u ^ (n + 1) + v ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · change Polynomial.aeval (u + v) (2 : Polynomial R) = u ^ 0 + v ^ 0
        rw [map_ofNat, pow_zero, pow_zero, one_add_one_eq_two]
      · change Polynomial.aeval (u + v) Polynomial.X = u ^ 1 + v ^ 1
        rw [Polynomial.aeval_X, pow_one, pow_one]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change Polynomial.aeval (u + v) (Polynomial.X * lucasPoly R (k + 1) - lucasPoly R k) =
        u ^ (k + 2) + v ^ (k + 2)
      rw [map_sub, map_mul, Polynomial.aeval_X, ih.2, ih.1]
      calc
        (u + v) * (u ^ (k + 1) + v ^ (k + 1)) - (u ^ k + v ^ k) =
            u ^ (k + 2) + v ^ (k + 2) + (u * v) * (v ^ k + u ^ k) - (u ^ k + v ^ k) := by ring
        _ = u ^ (k + 2) + v ^ (k + 2) := by
          rw [huv, one_mul, add_comm (v ^ k) (u ^ k), add_sub_cancel_right]
  exact (hpair m).1
/-- Normalized symmetric power basis $b_0 = 1$, $b_{m+1} = L_{m+1}$ of $R[Y]$. -/
noncomputable def symmBasisPoly (R : Type*) [CommRing R] : ℕ → Polynomial R
  | 0 => 1
  | m + 1 => lucasPoly R (m + 1)
private theorem X_mul_symmBasisPoly_zero (R : Type*) [CommRing R] :
    Polynomial.X * symmBasisPoly R 0 = symmBasisPoly R 1 := mul_one Polynomial.X
private theorem X_mul_symmBasisPoly_one (R : Type*) [CommRing R] :
    Polynomial.X * symmBasisPoly R 1 = symmBasisPoly R 2 + 2 • symmBasisPoly R 0 := by
  change Polynomial.X * Polynomial.X = (Polynomial.X * Polynomial.X - 2) + 2 • (1 : Polynomial R)
  rw [nsmul_one]
  ring
private theorem X_mul_symmBasisPoly_add_two (R : Type*) [CommRing R] (m : ℕ) :
    Polynomial.X * symmBasisPoly R (m + 2) =
      symmBasisPoly R (m + 3) + symmBasisPoly R (m + 1) := by
  change Polynomial.X * lucasPoly R (m + 2) =
    (Polynomial.X * lucasPoly R (m + 2) - lucasPoly R (m + 1)) + lucasPoly R (m + 1)
  rw [sub_add_cancel]
/-- Finite sign-orbit $\{m, -m\} \subset \mathbb{Z}$ of radius $m \in \mathbb{N}$. -/
def signOrbitFinset : ℕ → Finset ℤ
  | 0 => {0}
  | m + 1 => {((m + 1 : ℕ) : ℤ), -((m + 1 : ℕ) : ℤ)}
/-- Membership in `signOrbitFinset m` is equivalent to `z.natAbs = m`. -/
@[simp] theorem mem_signOrbitFinset {m : ℕ} {z : ℤ} :
    z ∈ signOrbitFinset m ↔ z.natAbs = m := by
  cases m with
  | zero => simp [signOrbitFinset]
  | succ k =>
    simp only [signOrbitFinset, Finset.mem_insert, Finset.mem_singleton]
    omega
/-- Self-reciprocal coordinate element $Y_k = X_k + X_k^{-1} \in \mathcal{L}_r(R)$. -/
noncomputable def symmCoord {r : ℕ} {R : Type*} [CommRing R] (k : Fin r) : TorusLaurent r R :=
  coordX k + coordXInv k
/-- Pure sign flips fix every self-reciprocal coordinate $Y_k = X_k + X_k^{-1}$. -/
@[simp] theorem weylAlgEquiv_ofSigns_symmCoord {r : ℕ} {R : Type*} [CommRing R]
    (ε : Fin r → Bool) (k : Fin r) :
    weylAlgEquiv (ofSigns ε) (symmCoord k : TorusLaurent r R) = symmCoord k := by
  rw [symmCoord, map_add, coordX, coordXInv, weylAlgEquiv_laurentBasis, weylAlgEquiv_laurentBasis,
    smul_neg, ofSigns_smul_basisCochar]
  cases ε k
  · rfl
  · simp [add_comm]
/-- Pure coordinate permutations permute `symmCoord` covariantly:
$\mathrm{ofPerm}\,\sigma(Y_k) = Y_{\sigma(k)}$. -/
@[simp] theorem weylAlgEquiv_ofPerm_symmCoord {r : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin r)) (k : Fin r) :
    weylAlgEquiv (ofPerm σ) (symmCoord k : TorusLaurent r R) = symmCoord (σ k) := by
  rw [symmCoord, map_add, coordX, coordXInv, weylAlgEquiv_laurentBasis, weylAlgEquiv_laurentBasis,
    smul_neg, ofPerm_smul_basisCochar]
  rfl
/-- Every `symmCoord k` belongs to `signInvariantSubalgebra r R`. -/
theorem symmCoord_mem_signInvariantSubalgebra {r : ℕ} {R : Type*} [CommRing R] (k : Fin r) :
    (symmCoord k : TorusLaurent r R) ∈ signInvariantSubalgebra r R :=
  fun ε ↦ weylAlgEquiv_ofSigns_symmCoord ε k
/-- Evaluation $R$-algebra homomorphism $R[Y_0, \dots, Y_{r-1}] \to \mathcal{L}_r(R)$ sending
$X_k \mapsto Y_k = X_k + X_k^{-1}$. -/
noncomputable def symmCoordAlgHom (r : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin r) R →ₐ[R] TorusLaurent r R :=
  MvPolynomial.aeval symmCoord
/-- `symmCoordAlgHom` intertwines `MvPolynomial.rename σ` with `weylAlgEquiv (ofPerm σ)`. -/
theorem weylAlgEquiv_ofPerm_symmCoordAlgHom {r : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin r)) (p : MvPolynomial (Fin r) R) :
    weylAlgEquiv (ofPerm σ) (symmCoordAlgHom r R p) =
      symmCoordAlgHom r R (MvPolynomial.rename σ p) := by
  have hhom : (weylAlgEquiv (ofPerm σ)).toAlgHom.comp (symmCoordAlgHom r R) =
      (symmCoordAlgHom r R).comp (MvPolynomial.rename σ) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [symmCoordAlgHom]
  exact AlgHom.congr_fun hhom p
/-- Multivariate Lucas–Vieta basis element $B_d = \prod_{k=0}^{r-1} b_{d_k}(X_k)$ in
`MvPolynomial (Fin r) R`. -/
noncomputable def mvSymmBasis (r : ℕ) (R : Type*) [CommRing R] (d : Fin r →₀ ℕ) :
    MvPolynomial (Fin r) R :=
  ∏ k : Fin r, Polynomial.aeval (MvPolynomial.X k) (symmBasisPoly R (d k))
/-- Componentwise `natAbs` multi-index of $\mu \in \mathbb{Z}^r$ as a `Finsupp`. -/
noncomputable def natAbsFinsupp {r : ℕ} (μ : CocharLattice r) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k ↦ (μ k).natAbs
@[simp] private theorem natAbsFinsupp_apply {r : ℕ} (μ : CocharLattice r) (k : Fin r) :
    natAbsFinsupp μ k = (μ k).natAbs := rfl
private theorem mvSymmBasis_zero (r : ℕ) (R : Type*) [CommRing R] : mvSymmBasis r R 0 = 1 := by
  simp [mvSymmBasis, symmBasisPoly]
private theorem mul_X_mvSymmBasis_mem_span (r : ℕ) (R : Type*) [CommRing R]
    (d : Fin r →₀ ℕ) (j : Fin r) :
    MvPolynomial.X j * mvSymmBasis r R d ∈
      Submodule.span R (Set.range (mvSymmBasis r R)) := by
  let S := Submodule.span R (Set.range (mvSymmBasis r R))
  have hb : ∀ e : Fin r →₀ ℕ, mvSymmBasis r R e ∈ S := fun e ↦ Submodule.subset_span ⟨e, rfl⟩
  let φ : Polynomial R →ₐ[R] MvPolynomial (Fin r) R := Polynomial.aeval (MvPolynomial.X j)
  have hsplit : mvSymmBasis r R d = φ (symmBasisPoly R (d j)) *
      ∏ k ∈ Finset.univ.erase j, Polynomial.aeval (MvPolynomial.X k) (symmBasisPoly R (d k)) := by
    rw [mvSymmBasis, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hupd : ∀ m : ℕ, φ (symmBasisPoly R m) *
      (∏ k ∈ Finset.univ.erase j, Polynomial.aeval (MvPolynomial.X k) (symmBasisPoly R (d k))) =
      mvSymmBasis r R (d.update j m) := fun m ↦ by
    rw [mvSymmBasis, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Finsupp.coe_update, Function.update_self]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  have hX : MvPolynomial.X j = φ Polynomial.X := (Polynomial.aeval_X (MvPolynomial.X j)).symm
  rw [hsplit, hX, ← mul_assoc, ← map_mul]
  match d j with
  | 0 =>
    rw [X_mul_symmBasisPoly_zero, hupd 1]
    exact hb (d.update j 1)
  | 1 =>
    rw [X_mul_symmBasisPoly_one, map_add, map_nsmul, add_mul, smul_mul_assoc, hupd 2, hupd 0]
    exact S.add_mem (hb (d.update j 2)) (S.nsmul_mem (hb (d.update j 0)) 2)
  | m + 2 =>
    rw [X_mul_symmBasisPoly_add_two, map_add, add_mul, hupd (m + 3), hupd (m + 1)]
    exact S.add_mem (hb (d.update j (m + 3))) (hb (d.update j (m + 1)))
/-- The multivariate Lucas–Vieta family `mvSymmBasis r R` spans `MvPolynomial (Fin r) R`
over $R$. -/
theorem mem_span_mvSymmBasis (r : ℕ) (R : Type*) [CommRing R] (p : MvPolynomial (Fin r) R) :
    p ∈ Submodule.span R (Set.range (mvSymmBasis r R)) := by
  let S := Submodule.span R (Set.range (mvSymmBasis r R))
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (MvPolynomial.C c : MvPolynomial (Fin r) R) = c • mvSymmBasis r R 0 := by
      rw [mvSymmBasis_zero, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
    rw [hc]
    exact S.smul_mem c (Submodule.subset_span ⟨0, rfl⟩)
  | add _ _ ha hb => exact S.add_mem ha hb
  | mul_X _ j hq =>
    rw [mul_comm]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨d, rfl⟩
      exact mul_X_mvSymmBasis_mem_span r R d j
    · rw [mul_zero]
      exact S.zero_mem
    · exact fun a b _ _ ha hb ↦ mul_add (MvPolynomial.X j) a b ▸ S.add_mem ha hb
    · exact fun c a _ ha ↦ mul_smul_comm c (MvPolynomial.X j) a ▸ S.smul_mem c ha
private theorem symmCoordAlgHom_aeval_symmBasisPoly {r : ℕ} (R : Type*) [CommRing R]
    (k : Fin r) (m : ℕ) :
    symmCoordAlgHom r R (Polynomial.aeval (MvPolynomial.X k) (symmBasisPoly R m)) =
      ∑ z ∈ signOrbitFinset m, laurentBasis R (z • basisCochar k) := by
  have hhom : (symmCoordAlgHom r R).comp (Polynomial.aeval (MvPolynomial.X k)) =
      Polynomial.aeval (symmCoord k : TorusLaurent r R) := by
    ext
    simp [symmCoordAlgHom]
  change ((symmCoordAlgHom r R).comp (Polynomial.aeval (MvPolynomial.X k))) (symmBasisPoly R m) = _
  rw [hhom]
  cases m with
  | zero => simp [symmBasisPoly, signOrbitFinset]
  | succ n =>
    change Polynomial.aeval (coordX k + coordXInv k : TorusLaurent r R) (lucasPoly R (n + 1)) = _
    rw [aeval_add_lucasPoly_of_mul_eq_one (coordX_mul_coordXInv k) (n + 1)]
    have hne : (((n + 1 : ℕ) : ℤ)) ≠ -(((n + 1 : ℕ) : ℤ)) := by omega
    rw [signOrbitFinset, Finset.sum_pair hne, coordX, coordXInv, laurentBasis_pow,
      laurentBasis_pow, natCast_zsmul, neg_zsmul, natCast_zsmul, smul_neg]
private theorem symmCoordAlgHom_mvSymmBasis (r : ℕ) (R : Type*) [CommRing R] (d : Fin r →₀ ℕ) :
    symmCoordAlgHom r R (mvSymmBasis r R d) =
      ∑ g ∈ Fintype.piFinset (fun k : Fin r ↦ signOrbitFinset (d k)), laurentBasis R g := by
  rw [mvSymmBasis, map_prod]
  simp_rw [symmCoordAlgHom_aeval_symmBasisPoly]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hprod : ∀ s : Finset (Fin r), (∏ k ∈ s, laurentBasis R (g k • basisCochar k)) =
      laurentBasis R (∑ k ∈ s, g k • basisCochar k) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, laurentBasis_zero]
    | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, laurentBasis_add, ih]
  rw [hprod Finset.univ, ← eq_sum_zsmul_basisCochar g]
private theorem coeff_finset_sum {ι : Type*} {r : ℕ} {R : Type*} [CommRing R]
    (s : Finset ι) (g : ι → TorusLaurent r R) (m : Multiplicative (Fin r → ℤ)) :
    (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
private theorem coeff_symmCoordAlgHom_mvSymmBasis (r : ℕ) (R : Type*) [CommRing R]
    (d : Fin r →₀ ℕ) (μ : CocharLattice r) :
    (symmCoordAlgHom r R (mvSymmBasis r R d)).coeff (Multiplicative.ofAdd μ) =
      if natAbsFinsupp μ = d then 1 else 0 := by
  rw [symmCoordAlgHom_mvSymmBasis, coeff_finset_sum]
  simp_rw [coeff_laurentBasis]
  have hmem_iff : μ ∈ Fintype.piFinset (fun k : Fin r ↦ signOrbitFinset (d k)) ↔
      natAbsFinsupp μ = d := by
    rw [Fintype.mem_piFinset, Finsupp.ext_iff]
    simp_rw [mem_signOrbitFinset]
    rfl
  by_cases hμ : μ ∈ Fintype.piFinset (fun k : Fin r ↦ signOrbitFinset (d k))
  · rw [Finset.sum_eq_single μ]
    · simp [hmem_iff.mp hμ]
    · exact fun b _ hbμ ↦ by simp [hbμ]
    · exact fun hnot ↦ False.elim (hnot hμ)
  · rw [Finset.sum_eq_zero]
    · simp [mt hmem_iff.mpr hμ]
    · exact fun b hb ↦ by simp [show b ≠ μ from fun h ↦ hμ (h ▸ hb)]
/-- Positive-orthant retraction $\mathcal{L}_r(R) \to R[Y_0, \dots, Y_{r-1}]$ mapping
$c X^\mu$ ($\mu \in \mathbb{N}^r$) to $c B_\mu$ and annihilating terms outside $\mathbb{N}^r$. -/
noncomputable def torusPositiveRetract (r : ℕ) (R : Type*) [CommRing R] :
    TorusLaurent r R →+ MvPolynomial (Fin r) R :=
  MonoidAlgebra.liftNC (MvPolynomial.C : R →+* MvPolynomial (Fin r) R).toAddMonoidHom fun m ↦
    if ∀ k : Fin r, 0 ≤ Multiplicative.toAdd m k then
      mvSymmBasis r R (natAbsFinsupp (Multiplicative.toAdd m)) else 0
private theorem torusPositiveRetract_single (r : ℕ) (R : Type*) [CommRing R]
    (m : Multiplicative (Fin r → ℤ)) (c : R) :
    torusPositiveRetract r R (MonoidAlgebra.single m c) = MvPolynomial.C c *
      (if ∀ k : Fin r, 0 ≤ Multiplicative.toAdd m k then
        mvSymmBasis r R (natAbsFinsupp (Multiplicative.toAdd m)) else 0) :=
  MonoidAlgebra.liftNC_single _ _ m c
private theorem torusPositiveRetract_smul (r : ℕ) (R : Type*) [CommRing R] (c : R)
    (f : TorusLaurent r R) :
    torusPositiveRetract r R (c • f) = c • torusPositiveRetract r R f := by
  have hsmul_c : ∀ q : MvPolynomial (Fin r) R, c • q = MvPolynomial.C c * q := fun q ↦ by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  induction f using MonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb, smul_add]
  | single m d =>
    rw [MonoidAlgebra.smul_single', torusPositiveRetract_single, torusPositiveRetract_single,
      hsmul_c, MvPolynomial.C_mul, mul_assoc]
/-- `torusPositiveRetract r R` is a left inverse to `symmCoordAlgHom r R`. -/
theorem torusPositiveRetract_symmCoordAlgHom_leftInverse (r : ℕ) (R : Type*)
    [CommRing R] (p : MvPolynomial (Fin r) R) :
    torusPositiveRetract r R (symmCoordAlgHom r R p) = p := by
  let φ : MvPolynomial (Fin r) R →ₗ[R] MvPolynomial (Fin r) R :=
    { toFun := fun q ↦ torusPositiveRetract r R (symmCoordAlgHom r R q)
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_smul' := fun c a ↦ by
        rw [AlgHom.map_smul_of_tower, torusPositiveRetract_smul, RingHom.id_apply] }
  have hbasis : ∀ d : Fin r →₀ ℕ, φ (mvSymmBasis r R d) = mvSymmBasis r R d := fun d ↦ by
    change torusPositiveRetract r R (symmCoordAlgHom r R (mvSymmBasis r R d)) = mvSymmBasis r R d
    rw [symmCoordAlgHom_mvSymmBasis, map_sum]
    let g₀ : CocharLattice r := fun k ↦ ((d k : ℕ) : ℤ)
    have hg₀_mem : g₀ ∈ Fintype.piFinset (fun k : Fin r ↦ signOrbitFinset (d k)) :=
      Fintype.mem_piFinset.mpr fun k ↦ mem_signOrbitFinset.mpr (Int.natAbs_natCast (d k))
    rw [Finset.sum_eq_single g₀]
    · rw [laurentBasis, laurentMonomial, torusPositiveRetract_single, map_one, one_mul]
      have hpos : ∀ k : Fin r, 0 ≤ g₀ k := fun k ↦ Int.natCast_nonneg (d k)
      have hna : natAbsFinsupp g₀ = d := Finsupp.ext fun k ↦ Int.natAbs_natCast (d k)
      simp [hpos, hna]
    · intro b hb hbg
      rw [laurentBasis, laurentMonomial, torusPositiveRetract_single, map_one, one_mul]
      have hnot : ¬ (∀ k : Fin r, 0 ≤ b k) := fun hnn ↦ hbg (funext fun k ↦ by
        have hbk := mem_signOrbitFinset.mp ((Fintype.mem_piFinset.mp hb) k)
        have hnnk := hnn k
        change b k = ((d k : ℕ) : ℤ)
        omega)
      simp [hnot]
    · exact fun hnot ↦ False.elim (hnot hg₀_mem)
  change φ p = p
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (mem_span_mvSymmBasis r R p)
  · rintro _ ⟨d, rfl⟩
    exact hbasis d
  · exact map_zero φ
  · exact fun a b _ _ (ha : φ a = a) (hb : φ b = b) ↦ by rw [map_add, ha, hb]
  · exact fun c a _ (ha : φ a = a) ↦ by rw [map_smul, ha]
/-- `symmCoordAlgHom r R` is injective over every commutative ring $R$. -/
theorem symmCoordAlgHom_injective (r : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (symmCoordAlgHom r R) :=
  Function.LeftInverse.injective (torusPositiveRetract_symmCoordAlgHom_leftInverse r R)
/-- On `signInvariantSubalgebra r R`, `torusPositiveRetract r R` is a right inverse to
`symmCoordAlgHom r R`. -/
theorem symmCoordAlgHom_torusPositiveRetract_eq_of_signInvariant (r : ℕ) (R : Type*)
    [CommRing R] {f : TorusLaurent r R} (hf : f ∈ signInvariantSubalgebra r R) :
    symmCoordAlgHom r R (torusPositiveRetract r R f) = f := by
  have hcoeff_abs : ∀ μ : CocharLattice r,
      f.coeff (Multiplicative.ofAdd (fun k ↦ ((μ k).natAbs : ℤ))) =
        f.coeff (Multiplicative.ofAdd μ) := fun μ ↦ by
    let ε : Fin r → Bool := fun k ↦ decide (μ k < 0)
    have hε : (ofSigns ε)⁻¹ • μ = fun k ↦ ((μ k).natAbs : ℤ) := by
      rw [ofSigns_inv]
      funext k
      rw [smul_apply]
      change cond (decide (μ k < 0)) (-μ k) (μ k) = ((μ k).natAbs : ℤ)
      by_cases hneg : μ k < 0
      · rw [decide_eq_true hneg, Bool.cond_true]
        omega
      · rw [decide_eq_false hneg, Bool.cond_false]
        omega
    have hc := congrArg (fun g : TorusLaurent r R ↦ g.coeff (Multiplicative.ofAdd μ)) (hf ε)
    rwa [coeff_weylAlgEquiv, hε] at hc
  have hret : torusPositiveRetract r R f = ∑ m ∈ f.coeff.support,
      if ∀ k : Fin r, 0 ≤ Multiplicative.toAdd m k then
        MvPolynomial.C (f.coeff m) * mvSymmBasis r R (natAbsFinsupp (Multiplicative.toAdd m))
      else 0 := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [torusPositiveRetract_single]
    split_ifs
    · rfl
    · exact mul_zero _
  ext m_idx
  let μ : CocharLattice r := Multiplicative.toAdd m_idx
  let m₀ : Multiplicative (Fin r → ℤ) := Multiplicative.ofAdd (fun k ↦ ((μ k).natAbs : ℤ))
  change (symmCoordAlgHom r R (torusPositiveRetract r R f)).coeff (Multiplicative.ofAdd μ) =
    f.coeff (Multiplicative.ofAdd μ)
  rw [hret, map_sum, coeff_finset_sum]
  have hterm : ∀ m : Multiplicative (Fin r → ℤ),
      (symmCoordAlgHom r R (if ∀ k : Fin r, 0 ≤ Multiplicative.toAdd m k then
        MvPolynomial.C (f.coeff m) * mvSymmBasis r R (natAbsFinsupp (Multiplicative.toAdd m))
      else 0)).coeff (Multiplicative.ofAdd μ) = if m = m₀ then f.coeff m else 0 := fun m ↦ by
    split_ifs with hm hmm₀ hmm₀
    · subst hmm₀
      have hna : natAbsFinsupp μ = natAbsFinsupp (Multiplicative.toAdd m₀) :=
        Finsupp.ext fun k ↦ (Int.natAbs_natCast (μ k).natAbs).symm
      rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, AlgHom.map_smul_of_tower,
        MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_symmCoordAlgHom_mvSymmBasis]
      simp [hna]
    · have hna : natAbsFinsupp μ ≠ natAbsFinsupp (Multiplicative.toAdd m) := fun heq ↦ hmm₀
        (Multiplicative.toAdd.injective (funext fun k ↦ by
          have hk : (μ k).natAbs = (Multiplicative.toAdd m k).natAbs :=
            congr_fun (congrArg DFunLike.coe heq) k
          have hnn := hm k
          change Multiplicative.toAdd m k = ((μ k).natAbs : ℤ)
          omega))
      rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, AlgHom.map_smul_of_tower,
        MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_symmCoordAlgHom_mvSymmBasis]
      simp [hna]
    · exact False.elim (hm (hmm₀ ▸ fun k ↦ Int.natCast_nonneg (μ k).natAbs))
    · simp
  simp_rw [hterm]
  by_cases hmem : m₀ ∈ f.coeff.support
  · rw [Finset.sum_eq_single m₀]
    · simp only [↓reduceIte]
      exact hcoeff_abs μ
    · exact fun b _ hbm ↦ by simp [hbm]
    · exact fun hnot ↦ False.elim (hnot hmem)
  · rw [Finset.sum_eq_zero]
    · have habs := hcoeff_abs μ
      rwa [Finsupp.notMem_support_iff.mp hmem] at habs
    · exact fun b hb ↦ by simp [show b ≠ m₀ from fun h ↦ hmem (h ▸ hb)]
/-- Exact range identification: the image of `symmCoordAlgHom r R` is
`signInvariantSubalgebra r R`. -/
theorem range_symmCoordAlgHom_eq_signInvariantSubalgebra (r : ℕ) (R : Type*) [CommRing R] :
    (symmCoordAlgHom r R).range = signInvariantSubalgebra r R := by
  ext f
  rw [AlgHom.mem_range]
  refine ⟨?_, fun hf ↦ ⟨torusPositiveRetract r R f,
    symmCoordAlgHom_torusPositiveRetract_eq_of_signInvariant r R hf⟩⟩
  rintro ⟨p, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [symmCoordAlgHom, MvPolynomial.aeval_C]
    exact (signInvariantSubalgebra r R).algebraMap_mem c
  | add _ _ ha hb =>
    rw [map_add]
    exact (signInvariantSubalgebra r R).add_mem ha hb
  | mul_X _ k hq =>
    rw [map_mul, symmCoordAlgHom, MvPolynomial.aeval_X]
    exact (signInvariantSubalgebra r R).mul_mem hq (symmCoord_mem_signInvariantSubalgebra k)
/-- Rank-$r$ sign-flip invariant isomorphism
$R[Y_0, \dots, Y_{r-1}] \xrightarrow{\sim} \mathcal{L}_r(R)^{(\mathbb{Z}/2\mathbb{Z})^r}$. -/
noncomputable def symmCoordEquiv (r : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin r) R ≃ₐ[R] signInvariantSubalgebra r R :=
  AlgEquiv.ofBijective
    ((symmCoordAlgHom r R).codRestrict (signInvariantSubalgebra r R) fun p ↦ by
      rw [← range_symmCoordAlgHom_eq_signInvariantSubalgebra]
      exact AlgHom.mem_range_self (symmCoordAlgHom r R) p)
    ⟨fun _ _ hpq ↦ symmCoordAlgHom_injective r R (congrArg Subtype.val hpq),
      fun ⟨f, hf⟩ ↦ ⟨torusPositiveRetract r R f,
        Subtype.ext (symmCoordAlgHom_torusPositiveRetract_eq_of_signInvariant r R hf)⟩⟩
/-- Symmetric polynomials in $Y_0, \dots, Y_{r-1}$ correspond bijectively to
$W_0(r)$-invariant torus Laurent polynomials. -/
theorem symmCoordAlgHom_mem_weylInvariant_iff_isSymmetric {r : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin r) R) :
    symmCoordAlgHom r R p ∈ weylInvariantSubalgebra r R ↔ p.IsSymmetric := by
  rw [weylInvariantSubalgebra_eq_inf, Algebra.mem_inf]
  have hsign : symmCoordAlgHom r R p ∈ signInvariantSubalgebra r R := by
    rw [← range_symmCoordAlgHom_eq_signInvariantSubalgebra]
    exact AlgHom.mem_range_self (symmCoordAlgHom r R) p
  rw [and_iff_right hsign, mem_permInvariantSubalgebra]
  exact ⟨fun hp σ ↦ symmCoordAlgHom_injective r R (by
      rw [← weylAlgEquiv_ofPerm_symmCoordAlgHom, hp σ]),
    fun hs σ ↦ by rw [weylAlgEquiv_ofPerm_symmCoordAlgHom, hs σ]⟩
/-- Isomorphism between symmetric polynomials in $r$ variables and
`weylInvariantSubalgebra r R`. -/
noncomputable def symmetricToWeylInvariantEquiv (r : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial.symmetricSubalgebra (Fin r) R ≃ₐ[R] weylInvariantSubalgebra r R :=
  AlgEquiv.ofBijective
    (((symmCoordAlgHom r R).comp (MvPolynomial.symmetricSubalgebra (Fin r) R).val).codRestrict
      (weylInvariantSubalgebra r R) fun p ↦
        (symmCoordAlgHom_mem_weylInvariant_iff_isSymmetric p.1).mpr p.2)
    ⟨fun _ _ hpq ↦ Subtype.ext (symmCoordAlgHom_injective r R (congrArg Subtype.val hpq)),
      fun ⟨f, hf⟩ ↦ by
        have hsign : f ∈ signInvariantSubalgebra r R := by
          rw [weylInvariantSubalgebra_eq_inf] at hf
          exact hf.1
        let p := torusPositiveRetract r R f
        have hp := symmCoordAlgHom_torusPositiveRetract_eq_of_signInvariant r R hsign
        exact ⟨⟨p, (symmCoordAlgHom_mem_weylInvariant_iff_isSymmetric p).mp (hp.symm ▸ hf)⟩,
          Subtype.ext hp⟩⟩
/-- Full rank-$r$ Chevalley–Satake polynomial algebra isomorphism
$R[Z_0, \dots, Z_{r-1}] \xrightarrow{\sim} \mathcal{L}_r(R)^{W_0(r)}$, sending $Z_j$ to
$e_{j+1}(X_0 + X_0^{-1}, \dots, X_{r-1} + X_{r-1}^{-1})$ (Cartier 1979, §§4.1–4.2). -/
noncomputable def chevalleySatakeEquiv (r : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin r) R ≃ₐ[R] weylInvariantSubalgebra r R :=
  (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).trans
    (symmetricToWeylInvariantEquiv r R)
/-- Explicit action of `chevalleySatakeEquiv r R` on the $j$-th polynomial generator `X j`. -/
@[simp] theorem coe_chevalleySatakeEquiv_X (r : ℕ) (R : Type*) [CommRing R] (j : Fin r) :
    ((chevalleySatakeEquiv r R (MvPolynomial.X j) : weylInvariantSubalgebra r R) :
      TorusLaurent r R) =
      MvPolynomial.aeval symmCoord (MvPolynomial.esymm (Fin r) R (j.val + 1)) := by
  simp [chevalleySatakeEquiv, symmetricToWeylInvariantEquiv, symmCoordAlgHom,
    MvPolynomial.esymmAlgHom]
/-- Canonical $R$-algebra isomorphism `Polynomial R ≃ₐ[R] MvPolynomial (Fin 1) R`. -/
noncomputable def finOneMvPolyEquiv (R : Type*) [CommRing R] :
    Polynomial R ≃ₐ[R] MvPolynomial (Fin 1) R :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)))
    (MvPolynomial.aeval fun _ : Fin 1 ↦ Polynomial.X)
    (MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i
      simp)
    (Polynomial.algHom_ext <| by simp)
/-- Univariate torus specialization $R[Y] \xrightarrow{\sim} \mathcal{L}_1(R)^{W_0(1)}$ sending
$Y \mapsto X_0 + X_0^{-1}$. -/
noncomputable def joukowskyTorusEquiv (R : Type*) [CommRing R] :
    Polynomial R ≃ₐ[R] weylInvariantSubalgebra 1 R :=
  (finOneMvPolyEquiv R).trans (chevalleySatakeEquiv 1 R)
/-- `joukowskyTorusEquiv R` sends `Polynomial.X` to `symmCoord 0` ($X_0 + X_0^{-1}$). -/
@[simp] theorem coe_joukowskyTorusEquiv_X (R : Type*) [CommRing R] :
    ((joukowskyTorusEquiv R Polynomial.X : weylInvariantSubalgebra 1 R) :
      TorusLaurent 1 R) = symmCoord 0 := by
  rw [joukowskyTorusEquiv, AlgEquiv.trans_apply]
  have hX : finOneMvPolyEquiv R Polynomial.X = MvPolynomial.X 0 := by simp [finOneMvPolyEquiv]
  rw [hX, coe_chevalleySatakeEquiv_X]
  change MvPolynomial.aeval symmCoord (MvPolynomial.esymm (Fin 1) R 1) = symmCoord 0
  rw [MvPolynomial.esymm_one, map_sum, Fin.sum_univ_one, MvPolynomial.aeval_X]
/-- Reciprocal involution $T^n \mapsto T^{-n}$ on Mathlib's univariate `LaurentPolynomial R`. -/
noncomputable def laurentInvolution (R : Type*) [CommRing R] :
    LaurentPolynomial R ≃ₐ[R] LaurentPolynomial R :=
  AddMonoidAlgebra.domCongr R R (AddEquiv.neg ℤ)
/-- Coefficient symmetry under `laurentInvolution`. -/
@[simp] theorem coeff_laurentInvolution (R : Type*) [CommRing R] (f : LaurentPolynomial R)
    (n : ℤ) : (laurentInvolution R f).coeff n = f.coeff (-n) := by
  rw [laurentInvolution, AddMonoidAlgebra.coeff_domCongr]
  rfl
/-- Self-reciprocal subalgebra $(R[T, T^{-1}])^{\mathbb{Z}/2\mathbb{Z}}$ of
`LaurentPolynomial R`. -/
noncomputable def laurentSelfReciprocalSubalgebra (R : Type*) [CommRing R] :
    Subalgebra R (LaurentPolynomial R) where
  carrier := {f : LaurentPolynomial R | laurentInvolution R f = f}
  algebraMap_mem' c := AlgEquiv.commutes (laurentInvolution R) c
  mul_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, map_mul, ha, hb]
  add_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, map_add, ha, hb]
/-- Self-reciprocal generator $T + T^{-1} \in R[T, T^{-1}]$. -/
noncomputable def laurentSymmGen (R : Type*) [CommRing R] : LaurentPolynomial R :=
  LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)
/-- Canonical $R$-algebra isomorphism `TorusLaurent 1 R ≃ₐ[R] LaurentPolynomial R` identifying
$X_0^n$ with $T^n$. -/
noncomputable def torusLaurentOneEquiv (R : Type*) [CommRing R] :
    TorusLaurent 1 R ≃ₐ[R] LaurentPolynomial R :=
  AlgEquiv.ofAlgHom
    (MonoidAlgebra.lift R (LaurentPolynomial R) (Multiplicative (Fin 1 → ℤ))
      { toFun := fun m ↦ LaurentPolynomial.T (Multiplicative.toAdd m 0)
        map_one' := LaurentPolynomial.T_zero
        map_mul' := fun _ _ ↦ LaurentPolynomial.T_add _ _ })
    (AddMonoidAlgebra.lift R (TorusLaurent 1 R) ℤ
      { toFun := fun n ↦
          MonoidAlgebra.single (Multiplicative.ofAdd fun _ : Fin 1 ↦ Multiplicative.toAdd n) 1
        map_one' := rfl
        map_mul' := fun x y ↦ by
          rw [MonoidAlgebra.single_mul_single, mul_one]
          exact congrArg (MonoidAlgebra.single · 1)
            (ofAdd_add (fun _ : Fin 1 ↦ Multiplicative.toAdd x)
              (fun _ : Fin 1 ↦ Multiplicative.toAdd y)) })
    (AddMonoidAlgebra.algHom_ext
      (fun z ↦ by
        rw [AlgHom.comp_apply, AddMonoidAlgebra.lift_single, one_smul]
        change MonoidAlgebra.lift R (LaurentPolynomial R) _ _ (MonoidAlgebra.single _ 1) = _
        rw [MonoidAlgebra.lift_single, one_smul]
        rfl)
      (AlgHom.ext fun a ↦ (AlgHom.commutes _ a).trans (AlgHom.commutes _ a).symm))
    (MonoidAlgebra.algHom_ext
      (fun m ↦ by
        have hm : (Multiplicative.ofAdd fun _ : Fin 1 ↦ Multiplicative.toAdd m 0) = m :=
          Multiplicative.toAdd.injective (funext fun i ↦ congrArg (Multiplicative.toAdd m)
            (Subsingleton.elim 0 i))
        rw [AlgHom.comp_apply, MonoidAlgebra.lift_single, one_smul]
        change AddMonoidAlgebra.lift R (TorusLaurent 1 R) ℤ _
          (AddMonoidAlgebra.single (Multiplicative.toAdd m 0) 1) = _
        rw [AddMonoidAlgebra.lift_single, one_smul]
        exact congrArg (MonoidAlgebra.single · 1) hm)
      (AlgHom.ext fun a ↦ (AlgHom.commutes _ a).trans (AlgHom.commutes _ a).symm))
private theorem coeff_torusLaurentOneEquiv (R : Type*) [CommRing R] (f : TorusLaurent 1 R)
    (z : ℤ) :
    (torusLaurentOneEquiv R f).coeff z = f.coeff (Multiplicative.ofAdd (fun _ : Fin 1 ↦ z)) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, AddMonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | single m c =>
    have h1 : torusLaurentOneEquiv R (MonoidAlgebra.single m c) =
        AddMonoidAlgebra.single (Multiplicative.toAdd m 0) c := by
      change MonoidAlgebra.lift R (LaurentPolynomial R) (Multiplicative (Fin 1 → ℤ)) _
        (MonoidAlgebra.single m c) = _
      rw [MonoidAlgebra.lift_single, LaurentPolynomial.smul_eq_C_mul,
        LaurentPolynomial.single_eq_C_mul_T]
      rfl
    rw [h1, AddMonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have heq : (Multiplicative.toAdd m 0 = z) ↔ (m = Multiplicative.ofAdd fun _ : Fin 1 ↦ z) :=
      ⟨fun h ↦ Multiplicative.toAdd.injective (funext fun i ↦
          Subsingleton.elim i 0 ▸ h),
        fun h ↦ congr_fun (congrArg Multiplicative.toAdd h) 0⟩
    simp [heq]
/-- Compatibility of `torusLaurentOneEquiv` with self-reciprocal and $W_0(1)$-invariance. -/
theorem mem_selfReciprocal_torusLaurentOneEquiv_iff (R : Type*) [CommRing R]
    (f : TorusLaurent 1 R) :
    torusLaurentOneEquiv R f ∈ laurentSelfReciprocalSubalgebra R ↔
      f ∈ weylInvariantSubalgebra 1 R := by
  change laurentInvolution R (torusLaurentOneEquiv R f) = torusLaurentOneEquiv R f ↔ _
  rw [LaurentPolynomial.ext_iff]
  simp_rw [coeff_laurentInvolution, coeff_torusLaurentOneEquiv]
  refine ⟨fun h w ↦ ?_, fun hf z ↦ ?_⟩
  · ext m
    have hp : w.perm = 1 := Subsingleton.elim w.perm 1
    have hs : (w⁻¹ • Multiplicative.toAdd m) =
        cond (w.signs 0) (-Multiplicative.toAdd m) (Multiplicative.toAdd m) := by
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [smul_apply, inv_perm, inv_signs, hp, inv_one, Equiv.Perm.coe_one, id_eq]
      cases w.signs 0
      · rfl
      · rfl
    have hm : Multiplicative.toAdd m = fun _ : Fin 1 ↦ Multiplicative.toAdd m 0 :=
      funext fun i ↦ congrArg (Multiplicative.toAdd m) (Subsingleton.elim i 0)
    change (weylAlgEquiv w f).coeff (Multiplicative.ofAdd (Multiplicative.toAdd m)) =
      f.coeff (Multiplicative.ofAdd (Multiplicative.toAdd m))
    rw [coeff_weylAlgEquiv, hs, hm]
    cases w.signs 0
    · rfl
    · exact h (Multiplicative.toAdd m 0)
  · have hc := congrArg
      (fun g : TorusLaurent 1 R ↦ g.coeff (Multiplicative.ofAdd (fun _ : Fin 1 ↦ z)))
      (hf (coordSignFlip 0))
    rw [coeff_weylAlgEquiv] at hc
    have hact : (coordSignFlip (0 : Fin 1))⁻¹ • (fun _ : Fin 1 ↦ z) = fun _ : Fin 1 ↦ -z := by
      funext i
      fin_cases i
      rfl
    rwa [hact] at hc
/-- Univariate Joukowsky–Chebyshev isomorphism
$R[Y] \xrightarrow{\sim} (R[T, T^{-1}])^{\mathbb{Z}/2\mathbb{Z}}$ on Mathlib's
`LaurentPolynomial R`, sending $Y \mapsto T + T^{-1}$. -/
noncomputable def joukowskyLaurentEquiv (R : Type*) [CommRing R] :
    Polynomial R ≃ₐ[R] laurentSelfReciprocalSubalgebra R :=
  (joukowskyTorusEquiv R).trans
    (AlgEquiv.ofAlgHom
      (((torusLaurentOneEquiv R).toAlgHom.comp (weylInvariantSubalgebra 1 R).val).codRestrict
        (laurentSelfReciprocalSubalgebra R) fun x ↦
          (mem_selfReciprocal_torusLaurentOneEquiv_iff R x.1).mpr x.2)
      (((torusLaurentOneEquiv R).symm.toAlgHom.comp
        (laurentSelfReciprocalSubalgebra R).val).codRestrict
        (weylInvariantSubalgebra 1 R) fun y ↦ by
          have hy := y.2
          rw [← mem_selfReciprocal_torusLaurentOneEquiv_iff R]
          simp [hy])
      (AlgHom.ext fun y ↦ Subtype.ext (AlgEquiv.apply_symm_apply (torusLaurentOneEquiv R) y.1))
      (AlgHom.ext fun x ↦ Subtype.ext (AlgEquiv.symm_apply_apply (torusLaurentOneEquiv R) x.1)))
/-- `joukowskyLaurentEquiv R` sends `Polynomial.X` to `laurentSymmGen R` ($T + T^{-1}$). -/
@[simp] theorem coe_joukowskyLaurentEquiv_X (R : Type*) [CommRing R] :
    ((joukowskyLaurentEquiv R Polynomial.X : laurentSelfReciprocalSubalgebra R) :
      LaurentPolynomial R) = laurentSymmGen R := by
  rw [joukowskyLaurentEquiv, AlgEquiv.trans_apply]
  change torusLaurentOneEquiv R ((joukowskyTorusEquiv R Polynomial.X :
    weylInvariantSubalgebra 1 R) : TorusLaurent 1 R) = laurentSymmGen R
  rw [coe_joukowskyTorusEquiv_X, symmCoord, map_add]
  have hpos : torusLaurentOneEquiv R (coordX 0) = LaurentPolynomial.T 1 := by
    change MonoidAlgebra.lift R (LaurentPolynomial R) _ _ (MonoidAlgebra.single _ 1) = _
    rw [MonoidAlgebra.lift_single, one_smul]
    change LaurentPolynomial.T (basisCochar (0 : Fin 1) 0) = LaurentPolynomial.T 1
    rw [basisCochar_self]
  have hneg : torusLaurentOneEquiv R (coordXInv 0) = LaurentPolynomial.T (-1) := by
    change MonoidAlgebra.lift R (LaurentPolynomial R) _ _ (MonoidAlgebra.single _ 1) = _
    rw [MonoidAlgebra.lift_single, one_smul]
    change LaurentPolynomial.T ((-basisCochar (0 : Fin 1)) 0) = LaurentPolynomial.T (-1)
    rw [Pi.neg_apply, basisCochar_self]
  rw [hpos, hneg, laurentSymmGen]

/-! ### Dominant $W_0(r)$-orbit sums, concrete low-rank evaluations, and semidirect sharpness -/

/-- Finite $W_0(r)$-orbit $\{w \bullet \mu \mid w \in W_0(r)\} \subseteq \mathbb{Z}^r$. -/
def weylOrbitFinset {r : ℕ} (μ : CocharLattice r) : Finset (CocharLattice r) :=
  Finset.univ.image fun w : HyperoctahedralWeyl r ↦ w • μ
/-- Membership in `weylOrbitFinset μ` characterizes the $W_0(r)$-orbit of $\mu$. -/
@[simp] theorem mem_weylOrbitFinset {r : ℕ} {μ ν : CocharLattice r} :
    ν ∈ weylOrbitFinset μ ↔ ∃ w : HyperoctahedralWeyl r, w • μ = ν := by
  simp [weylOrbitFinset]
/-- Invariance of `weylOrbitFinset` along any $W_0(r)$-translate. -/
@[simp] theorem weylOrbitFinset_smul {r : ℕ} (w : HyperoctahedralWeyl r) (μ : CocharLattice r) :
    weylOrbitFinset (w • μ) = weylOrbitFinset μ := by
  ext ν
  simp only [mem_weylOrbitFinset]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g * w, by rw [mul_smul, hg]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g * w⁻¹, by rw [mul_smul, inv_smul_smul, hg]⟩⟩
/-- Distinct-orbit character sum $\sum_{\nu \in W_0(r) \cdot \mu} X^\nu \in \mathcal{L}_r(R)$. -/
noncomputable def orbitSum {r : ℕ} {R : Type*} [CommRing R] (μ : CocharLattice r) :
    TorusLaurent r R :=
  ∑ ν ∈ weylOrbitFinset μ, laurentBasis R ν
/-- Coefficient of `orbitSum μ` is the indicator of `weylOrbitFinset μ`. -/
theorem coeff_orbitSum {r : ℕ} {R : Type*} [CommRing R] (μ ν : CocharLattice r) :
    (orbitSum μ : TorusLaurent r R).coeff (Multiplicative.ofAdd ν) =
      if ν ∈ weylOrbitFinset μ then 1 else 0 := by
  rw [orbitSum, coeff_finset_sum]
  simp_rw [coeff_laurentBasis]
  by_cases hν : ν ∈ weylOrbitFinset μ
  · rw [Finset.sum_eq_single ν]
    · simp [hν]
    · exact fun b _ hbν ↦ by simp [hbν]
    · exact fun hnot ↦ False.elim (hnot hν)
  · rw [Finset.sum_eq_zero]
    · simp [hν]
    · exact fun b hb ↦ by simp [show b ≠ ν from fun h ↦ hν (h ▸ hb)]
/-- `orbitSum` at the zero cocharacter equals $1$. -/
@[simp] theorem orbitSum_zero (r : ℕ) (R : Type*) [CommRing R] :
    (orbitSum (0 : CocharLattice r) : TorusLaurent r R) = 1 := by
  have horb : weylOrbitFinset (0 : CocharLattice r) = {0} := Finset.ext fun _ ↦ by simp [eq_comm]
  rw [orbitSum, horb, Finset.sum_singleton, laurentBasis_zero]
/-- `orbitSum` is constant along $W_0(r)$-orbits. -/
@[simp] theorem orbitSum_smul {r : ℕ} {R : Type*} [CommRing R]
    (w : HyperoctahedralWeyl r) (μ : CocharLattice r) :
    (orbitSum (w • μ) : TorusLaurent r R) = orbitSum μ := by
  rw [orbitSum, orbitSum, weylOrbitFinset_smul]
/-- Every `orbitSum μ` coincides with `orbitSum (dominantRep μ)`. -/
theorem orbitSum_eq_orbitSum_dominantRep {r : ℕ} {R : Type*} [CommRing R]
    (μ : CocharLattice r) : (orbitSum μ : TorusLaurent r R) = orbitSum (dominantRep μ) := by
  rw [← dominantWeyl_smul μ, orbitSum_smul]
/-- Every `orbitSum μ` belongs to `weylInvariantSubalgebra r R`. -/
theorem orbitSum_mem_weylInvariantSubalgebra {r : ℕ} {R : Type*} [CommRing R]
    (μ : CocharLattice r) : (orbitSum μ : TorusLaurent r R) ∈ weylInvariantSubalgebra r R := by
  intro w
  ext m
  let ν : CocharLattice r := Multiplicative.toAdd m
  change (weylAlgEquiv w (orbitSum μ)).coeff (Multiplicative.ofAdd ν) =
    (orbitSum μ).coeff (Multiplicative.ofAdd ν)
  rw [coeff_weylAlgEquiv, coeff_orbitSum, coeff_orbitSum]
  have hiff : w⁻¹ • ν ∈ weylOrbitFinset μ ↔ ν ∈ weylOrbitFinset μ := by
    simp only [mem_weylOrbitFinset]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨w * g, by rw [mul_smul, hg, smul_inv_smul]⟩,
      fun ⟨g, hg⟩ ↦ ⟨w⁻¹ * g, by rw [mul_smul, hg]⟩⟩
  simp only [hiff]
/-- Every $W_0(r)$-invariant Laurent polynomial decomposes as a finite $R$-linear combination
of dominant orbit sums `orbitSum λ` ($\lambda \in X_*(A)^+$). -/
theorem eq_sum_dominant_orbitSum_of_mem_weylInvariantSubalgebra {r : ℕ} {R : Type*} [CommRing R]
    {f : TorusLaurent r R} (hf : f ∈ weylInvariantSubalgebra r R) :
    f = ∑ d ∈ f.coeff.support.image (fun m ↦ dominantRep (Multiplicative.toAdd m)),
      f.coeff (Multiplicative.ofAdd d) • orbitSum d := by
  let D := f.coeff.support.image (fun m ↦ dominantRep (Multiplicative.toAdd m))
  ext m_idx
  let ν : CocharLattice r := Multiplicative.toAdd m_idx
  change f.coeff (Multiplicative.ofAdd ν) =
    (∑ d ∈ D, f.coeff (Multiplicative.ofAdd d) • orbitSum d).coeff (Multiplicative.ofAdd ν)
  rw [coeff_finset_sum]
  have hterm : ∀ d ∈ D, (f.coeff (Multiplicative.ofAdd d) • orbitSum d : TorusLaurent r R).coeff
      (Multiplicative.ofAdd ν) = if d = dominantRep ν then f.coeff (Multiplicative.ofAdd d) else 0
      := fun d hd ↦ by
    have hdom_d : IsDominantCochar d := by
      rcases Finset.mem_image.mp hd with ⟨_, _, rfl⟩
      exact isDominantCochar_dominantRep _
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_orbitSum]
    have hiff : ν ∈ weylOrbitFinset d ↔ d = dominantRep ν := by
      rw [mem_weylOrbitFinset]
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hdn ↦ ⟨(dominantWeyl ν)⁻¹, ?_⟩⟩
      · rw [← hw, dominantRep_smul, dominantRep_eq_self_of_isDominantCochar hdom_d]
      · rw [hdn, inv_smul_eq_iff, eq_comm]
        exact dominantWeyl_smul ν
    simp only [hiff]
    by_cases hνd : d = dominantRep ν
    · simp [hνd]
    · simp [hνd]
  rw [Finset.sum_congr rfl hterm]
  have hf_dom : f.coeff (Multiplicative.ofAdd (dominantRep ν)) =
      f.coeff (Multiplicative.ofAdd ν) := by
    have hc := congrArg
      (fun g : TorusLaurent r R ↦ g.coeff (Multiplicative.ofAdd (dominantRep ν)))
      (hf (dominantWeyl ν))
    rw [coeff_weylAlgEquiv, ← dominantWeyl_smul ν, inv_smul_smul, dominantWeyl_smul] at hc
    exact hc.symm
  by_cases hmem : dominantRep ν ∈ D
  · rw [Finset.sum_eq_single (dominantRep ν)]
    · simp only [↓reduceIte]
      exact hf_dom.symm
    · exact fun b _ hbd ↦ by simp [hbd]
    · exact fun hnot ↦ False.elim (hnot hmem)
  · rw [Finset.sum_eq_zero]
    · exact Classical.byContradiction fun hne ↦ hmem
        (Finset.mem_image.mpr ⟨Multiplicative.ofAdd ν, Finsupp.mem_support_iff.mpr hne, rfl⟩)
    · exact fun b hb ↦ by simp [show b ≠ dominantRep ν from fun h ↦ hmem (h ▸ hb)]
/-- Order $|W_0(1)| = 2$. -/
theorem card_hyperoctahedralWeyl_one : Fintype.card (HyperoctahedralWeyl 1) = 2 :=
  card_hyperoctahedralWeyl 1
/-- Order $|W_0(2)| = 8$ of the dihedral/hyperoctahedral group of type $BC_2 / C_2$. -/
theorem card_hyperoctahedralWeyl_two : Fintype.card (HyperoctahedralWeyl 2) = 8 :=
  card_hyperoctahedralWeyl 2
/-- Order $|W_0(3)| = 48$ of the octahedral group of type $BC_3 / C_3$. -/
theorem card_hyperoctahedralWeyl_three : Fintype.card (HyperoctahedralWeyl 3) = 48 :=
  card_hyperoctahedralWeyl 3
/-- Rank-$1$ Chebyshev identity $(X_0 + X_0^{-1})^2 - 2 = X_0^2 + X_0^{-2}$ over $\mathbb{Z}$. -/
theorem symmCoord_zero_sq_sub_two :
    (symmCoord (0 : Fin 1) : TorusLaurent 1 ℤ) ^ 2 - 2 = coordX 0 ^ 2 + coordXInv 0 ^ 2 := by
  have h := aeval_add_lucasPoly_of_mul_eq_one (R := ℤ)
    (coordX_mul_coordXInv (0 : Fin 1) (R := ℤ)) 2
  rwa [lucasPoly_two, map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at h
/-- Rank-$1$ cubic Chebyshev identity $(X_0 + X_0^{-1})^3 - 3(X_0 + X_0^{-1}) = X_0^3 + X_0^{-3}$
over $\mathbb{Z}$. -/
theorem symmCoord_zero_cube_sub_three :
    (symmCoord (0 : Fin 1) : TorusLaurent 1 ℤ) ^ 3 - 3 * symmCoord 0 =
      coordX 0 ^ 3 + coordXInv 0 ^ 3 := by
  have h := aeval_add_lucasPoly_of_mul_eq_one (R := ℤ)
    (coordX_mul_coordXInv (0 : Fin 1) (R := ℤ)) 3
  rwa [lucasPoly_three, map_sub, map_pow, map_mul, Polynomial.aeval_X, map_ofNat] at h
/-- Rank-$2$ Chevalley–Satake evaluation at `X 0`: $e_1(Y_0, Y_1) = Y_0 + Y_1$. -/
theorem chevalleySatakeEquiv_two_X_zero :
    ((chevalleySatakeEquiv 2 ℤ (MvPolynomial.X 0) : weylInvariantSubalgebra 2 ℤ) :
      TorusLaurent 2 ℤ) = symmCoord 0 + symmCoord 1 := by
  rw [coe_chevalleySatakeEquiv_X]
  change MvPolynomial.aeval symmCoord (MvPolynomial.esymm (Fin 2) ℤ 1) = _
  rw [MvPolynomial.esymm_one, map_sum, Fin.sum_univ_two, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
/-- Rank-$2$ Chevalley–Satake evaluation at `X 1`: $e_2(Y_0, Y_1) = Y_0 Y_1$. -/
theorem chevalleySatakeEquiv_two_X_one :
    ((chevalleySatakeEquiv 2 ℤ (MvPolynomial.X 1) : weylInvariantSubalgebra 2 ℤ) :
      TorusLaurent 2 ℤ) = symmCoord 0 * symmCoord 1 := by
  rw [coe_chevalleySatakeEquiv_X]
  change MvPolynomial.aeval symmCoord (MvPolynomial.esymm (Fin 2) ℤ 2) = _
  rw [MvPolynomial.esymm, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by
    decide, Finset.sum_singleton, map_prod, Fin.prod_univ_two, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X]
/-- Rank-$2$ fundamental orbit sum $\mathrm{orbitSum}\,(1, 0) = Y_0 + Y_1$ over $\mathbb{Z}$. -/
theorem orbitSum_two_one_zero :
    (orbitSum (![1, 0] : CocharLattice 2) : TorusLaurent 2 ℤ) = symmCoord 0 + symmCoord 1 := by
  have horb : weylOrbitFinset (![1, 0] : CocharLattice 2) =
      {basisCochar 0, -basisCochar 0, basisCochar 1, -basisCochar 1} := by decide
  have h01 : basisCochar (0 : Fin 2) ∉
      ({-basisCochar 0, basisCochar 1, -basisCochar 1} : Finset (CocharLattice 2)) := by decide
  have h12 : (-basisCochar (0 : Fin 2)) ∉
      ({basisCochar 1, -basisCochar 1} : Finset (CocharLattice 2)) := by decide
  have h23 : basisCochar (1 : Fin 2) ≠ -basisCochar 1 := by decide
  rw [orbitSum, horb, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_pair h23]
  simp only [symmCoord, coordX, coordXInv]
  ring
/-- Rank-$3$ Chevalley–Satake evaluation at `X 0`: $e_1(Y_0, Y_1, Y_2) = Y_0 + Y_1 + Y_2$. -/
theorem chevalleySatakeEquiv_three_X_zero :
    ((chevalleySatakeEquiv 3 ℤ (MvPolynomial.X 0) : weylInvariantSubalgebra 3 ℤ) :
      TorusLaurent 3 ℤ) = symmCoord 0 + symmCoord 1 + symmCoord 2 := by
  rw [coe_chevalleySatakeEquiv_X]
  change MvPolynomial.aeval symmCoord (MvPolynomial.esymm (Fin 3) ℤ 1) = _
  rw [MvPolynomial.esymm_one, map_sum, Fin.sum_univ_three, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
/-- Rank-$3$ Chevalley–Satake evaluation at `X 2`: $e_3(Y_0, Y_1, Y_2) = Y_0 Y_1 Y_2$. -/
theorem chevalleySatakeEquiv_three_X_two :
    ((chevalleySatakeEquiv 3 ℤ (MvPolynomial.X 2) : weylInvariantSubalgebra 3 ℤ) :
      TorusLaurent 3 ℤ) = symmCoord 0 * symmCoord 1 * symmCoord 2 := by
  rw [coe_chevalleySatakeEquiv_X]
  change MvPolynomial.aeval symmCoord (MvPolynomial.esymm (Fin 3) ℤ 3) = _
  rw [MvPolynomial.esymm, show (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} by
    decide, Finset.sum_singleton, map_prod, Fin.prod_univ_three, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
/-- Concrete rank-$2$ dominant representative: `![3, 1]` is dominant and equals `(-1, 3)⁺`. -/
theorem dominantRep_two_example :
    IsDominantCochar (![3, 1] : CocharLattice 2) ∧
      dominantRep (![-1, 3] : CocharLattice 2) = ![3, 1] := by
  let w : HyperoctahedralWeyl 2 := ofSigns ![false, true] * ofPerm (Equiv.swap 0 1)
  have hw : w • (![-1, 3] : CocharLattice 2) = ![3, 1] := by decide
  have hdom : IsDominantCochar (![3, 1] : CocharLattice 2) := ⟨by decide, by decide⟩
  exact ⟨hdom, by rw [← dominantRep_smul w ![-1, 3], hw,
    dominantRep_eq_self_of_isDominantCochar hdom]⟩
/-- Concrete rank-$3$ dominant representative: `![5, 3, 2]` is dominant, equal to `(-2, 5, -3)⁺`. -/
theorem dominantRep_three_example :
    IsDominantCochar (![5, 3, 2] : CocharLattice 3) ∧
      dominantRep (![-2, 5, -3] : CocharLattice 3) = ![5, 3, 2] := by
  let w : HyperoctahedralWeyl 3 :=
    ofSigns ![false, true, true] * ofPerm (Equiv.swap 0 1 * Equiv.swap 0 2)
  have hw : w • (![-2, 5, -3] : CocharLattice 3) = ![5, 3, 2] := by decide
  have hdom : IsDominantCochar (![5, 3, 2] : CocharLattice 3) := ⟨by decide, by decide⟩
  exact ⟨hdom, by rw [← dominantRep_smul w ![-2, 5, -3], hw,
    dominantRep_eq_self_of_isDominantCochar hdom]⟩
/-- Sharpness witness 1: $X_0 + X_1 \in \mathcal{L}_2(\mathbb{Z})^{S_2}$ is $S_2$-symmetric. -/
theorem coordX_zero_add_coordX_one_mem_permInvariant :
    (coordX 0 + coordX 1 : TorusLaurent 2 ℤ) ∈ permInvariantSubalgebra 2 ℤ := fun σ ↦ by
  rw [map_add, coordX, coordX, weylAlgEquiv_laurentBasis, weylAlgEquiv_laurentBasis,
    ofPerm_smul_basisCochar, ofPerm_smul_basisCochar]
  fin_cases σ
  · rfl
  · exact add_comm _ _
/-- Sharpness witness 1 (negation): $X_0 + X_1 \notin \mathcal{L}_2(\mathbb{Z})^{W_0(2)}$. -/
theorem coordX_zero_add_coordX_one_not_mem_weylInvariant :
    (coordX 0 + coordX 1 : TorusLaurent 2 ℤ) ∉ weylInvariantSubalgebra 2 ℤ := fun hmem ↦ by
  have hc := congrArg (fun f : TorusLaurent 2 ℤ ↦
    f.coeff (Multiplicative.ofAdd (basisCochar (0 : Fin 2)))) (hmem (coordSignFlip 0))
  have hact : (coordSignFlip (0 : Fin 2))⁻¹ • basisCochar (0 : Fin 2) =
      -basisCochar (0 : Fin 2) := by decide
  rw [coeff_weylAlgEquiv, hact] at hc
  simp only [coordX, MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_laurentBasis] at hc
  have h1 : basisCochar (0 : Fin 2) ≠ -basisCochar (0 : Fin 2) := by decide
  have h2 : basisCochar (1 : Fin 2) ≠ -basisCochar (0 : Fin 2) := by decide
  have h3 : basisCochar (1 : Fin 2) ≠ basisCochar (0 : Fin 2) := by decide
  simp [h1, h2, h3] at hc
/-- Strictness of $W_0(2)$-invariance inside $S_2$-invariance over $\mathbb{Z}$. -/
theorem weylInvariantSubalgebra_lt_permInvariantSubalgebra :
    weylInvariantSubalgebra 2 ℤ < permInvariantSubalgebra 2 ℤ :=
  lt_of_le_of_ne (weylInvariantSubalgebra_eq_inf 2 ℤ ▸ inf_le_right) fun heq ↦
    coordX_zero_add_coordX_one_not_mem_weylInvariant
      (heq ▸ coordX_zero_add_coordX_one_mem_permInvariant)
/-- Sharpness witness 2: $X_0 + X_0^{-1} \notin \mathcal{L}_2(\mathbb{Z})^{W_0(2)}$. -/
theorem symmCoord_zero_not_mem_weylInvariant_two :
    (symmCoord (0 : Fin 2) : TorusLaurent 2 ℤ) ∉ weylInvariantSubalgebra 2 ℤ := fun hmem ↦ by
  have hw := hmem (ofPerm (Equiv.swap 0 1))
  rw [weylAlgEquiv_ofPerm_symmCoord, Equiv.swap_apply_left] at hw
  have hc := congrArg (fun f : TorusLaurent 2 ℤ ↦
    f.coeff (Multiplicative.ofAdd (basisCochar (0 : Fin 2)))) hw
  simp only [symmCoord, coordX, coordXInv, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_laurentBasis] at hc
  have h1 : basisCochar (1 : Fin 2) ≠ basisCochar (0 : Fin 2) := by decide
  have h2 : -basisCochar (1 : Fin 2) ≠ basisCochar (0 : Fin 2) := by decide
  have h3 : -basisCochar (0 : Fin 2) ≠ basisCochar (0 : Fin 2) := by decide
  simp [h1, h2, h3] at hc
/-- Strictness of $W_0(2)$-invariance inside $(\mathbb{Z}/2\mathbb{Z})^2$-invariance over
$\mathbb{Z}$. -/
theorem weylInvariantSubalgebra_lt_signInvariantSubalgebra :
    weylInvariantSubalgebra 2 ℤ < signInvariantSubalgebra 2 ℤ :=
  lt_of_le_of_ne (weylInvariantSubalgebra_eq_inf 2 ℤ ▸ inf_le_left) fun heq ↦
    symmCoord_zero_not_mem_weylInvariant_two (heq ▸ symmCoord_mem_signInvariantSubalgebra 0)

end UnramifiedUnitarySatake.RelativeWeylInvariant
end
