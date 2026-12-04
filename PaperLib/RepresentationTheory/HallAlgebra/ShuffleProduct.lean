module

public import PaperLib.RepresentationTheory.HallAlgebra.EllipticHall
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Feigin–Odesskii Shuffle Product and Burban–Schiffmann Realizations

This module formalizes:

1. **Symmetrization, rational shuffle seeds, and the Feigin–Odesskii shuffle product**: symmetric
   functions `IsSymmetricFn`, unnormalized symmetrization `symmetrize`, rational seed numerators
   `rationalShuffleSeed` and their symmetrizations `symmetrizedShuffleSeed` built on
   `EllipticHallAlgebra.floorStepExponent`, slope-shift equivariance, block-permutation invariance
   via `Equiv.Perm.finSumPerm`, pre-shuffle associativity along `finAddAssocEquiv`, left and right
   symmetrization absorption, full Feigin–Odesskii shuffle associativity, and a non-commutativity
   witness for an asymmetric mixing kernel.
2. **Burban–Schiffmann elliptic Hall realizations and positive-slope half-subalgebras**: the
   predicate `IsEllipticHallRealization` encoding the central-charge, collinear, empty-triangle,
   and primitive-ray Newton relations in an arbitrary associative ring, functorial pushforward along
   ring homomorphisms, denominator cancellation under the framed-sheaf $(q^r, 1)$ and Fock
   $(1, q^{-1})$ central specializations, the positive-slope half-subalgebra `slopeHalfSubalgebra`,
   intertwining propagation from generators, and explicit existence and non-existence examples over
   $\mathbb{Q}$.

## Main declarations

- `EllipticHallAlgebra.IsSymmetricFn`, `EllipticHallAlgebra.symmetrize`,
  `EllipticHallAlgebra.isSymmetricFn_symmetrize`,
  `EllipticHallAlgebra.symmetrize_mul_of_isSymmetricFn`,
  `EllipticHallAlgebra.symmetrize_of_isSymmetricFn`, `EllipticHallAlgebra.symmetrize_symmetrize`
- `EllipticHallAlgebra.rationalShuffleSeed`, `EllipticHallAlgebra.symmetrizedShuffleSeed`,
  `EllipticHallAlgebra.symmetrizedShuffleSeed_add_mul`
- `EllipticHallAlgebra.finBlockLeft`, `EllipticHallAlgebra.finBlockRight`,
  `EllipticHallAlgebra.finAddAssocEquiv`, `EllipticHallAlgebra.shuffleCrossFactor`,
  `EllipticHallAlgebra.preShuffle`, `EllipticHallAlgebra.shuffleProd`,
  `EllipticHallAlgebra.preShuffle_assoc`, `EllipticHallAlgebra.shuffleProd_symmetrize_left`,
  `EllipticHallAlgebra.shuffleProd_symmetrize_right`, `EllipticHallAlgebra.shuffleProd_assoc`,
  `EllipticHallAlgebra.exists_shuffleProd_ne_comm`
- `EllipticHallAlgebra.IsEllipticHallRealization`,
  `EllipticHallAlgebra.IsEllipticHallRealization.map`,
  `EllipticHallAlgebra.IsEllipticHallRealization.collinear_framed_cancel`,
  `EllipticHallAlgebra.IsEllipticHallRealization.collinear_fock_cancel`,
  `EllipticHallAlgebra.slopeHalfSubalgebra`,
  `EllipticHallAlgebra.intertwines_slopeHalfSubalgebra_of_generators`,
  `EllipticHallAlgebra.exists_isEllipticHallRealization`,
  `EllipticHallAlgebra.exists_not_isEllipticHallRealization`
-/

public section

namespace EllipticHallAlgebra

open scoped BigOperators

/-! ### Symmetrization and Symmetric Functions -/

section Symmetrization

/-- A function $f : \alpha^n \to \beta$ is symmetric if it is invariant under permuting its
$n$ coordinates. -/
@[expose]
def IsSymmetricFn {n : ℕ} {α β : Type*} (f : (Fin n → α) → β) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → α), f (z ∘ σ) = f z

/-- Unfolded characterization of `EllipticHallAlgebra.IsSymmetricFn`. -/
lemma isSymmetricFn_iff {n : ℕ} {α β : Type*} {f : (Fin n → α) → β} :
    IsSymmetricFn f ↔ ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → α), f (z ∘ σ) = f z := Iff.rfl

/-- Existence of a symmetric function on `Fin 2 → ℤ`. -/
lemma exists_isSymmetricFn : ∃ f : (Fin 2 → ℤ) → ℤ, IsSymmetricFn f :=
  ⟨fun z ↦ z 0 + z 1, fun σ z ↦ by simpa [Fin.sum_univ_two] using Equiv.sum_comp σ z⟩

/-- Existence of a non-symmetric function on `Fin 2 → ℤ`. -/
lemma exists_not_isSymmetricFn : ∃ f : (Fin 2 → ℤ) → ℤ, ¬ IsSymmetricFn f :=
  ⟨fun z ↦ z 0, fun h ↦ by have h0 := h (Equiv.swap (0 : Fin 2) 1) ![0, 1]; simp at h0⟩

/-- Unnormalized symmetrization $\mathrm{Sym}_n(f)(z) = \sum_{\sigma \in \mathfrak{S}_n}
f(z \circ \sigma)$ for $f : \alpha^n \to A$ valued in an additive commutative monoid $A$. -/
@[expose]
def symmetrize {n : ℕ} {α A : Type*} [AddCommMonoid A] (f : (Fin n → α) → A)
    (z : Fin n → α) : A :=
  ∑ σ : Equiv.Perm (Fin n), f (z ∘ σ)

/-- Definitional equality for `EllipticHallAlgebra.symmetrize`. -/
lemma symmetrize_def {n : ℕ} {α A : Type*} [AddCommMonoid A] (f : (Fin n → α) → A) :
    symmetrize f = fun z ↦ ∑ σ : Equiv.Perm (Fin n), f (z ∘ σ) := rfl

/-- Pointwise evaluation of `EllipticHallAlgebra.symmetrize`. -/
@[simp, grind =]
lemma symmetrize_apply {n : ℕ} {α A : Type*} [AddCommMonoid A] (f : (Fin n → α) → A)
    (z : Fin n → α) : symmetrize f z = ∑ σ : Equiv.Perm (Fin n), f (z ∘ σ) := rfl

/-- The symmetrization $\mathrm{Sym}_n(f)$ of any function $f : \alpha^n \to A$ is symmetric. -/
theorem isSymmetricFn_symmetrize {n : ℕ} {α A : Type*} [AddCommMonoid A]
    (f : (Fin n → α) → A) : IsSymmetricFn (symmetrize f) := fun τ _ ↦
  Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl

/-- Multiplying by a symmetric function $X$ factors out of $\mathrm{Sym}_n$. -/
theorem symmetrize_mul_of_isSymmetricFn {n : ℕ} {α K : Type*} [Semiring K]
    {r X : (Fin n → α) → K} (hX : IsSymmetricFn X) (z : Fin n → α) :
    symmetrize (fun w ↦ r w * X w) z = symmetrize r z * X z := by
  simp only [symmetrize_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [hX σ z]

/-- Symmetrizing an already symmetric function $X$ multiplies it by $n!$. -/
theorem symmetrize_of_isSymmetricFn {n : ℕ} {α A : Type*} [AddCommMonoid A]
    {X : (Fin n → α) → A} (hX : IsSymmetricFn X) (z : Fin n → α) :
    symmetrize X z = n.factorial • X z := by
  simp only [symmetrize_apply]
  rw [Finset.sum_congr rfl fun σ _ ↦ hX σ z, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- Iterated symmetrization satisfies
$\mathrm{Sym}_n(\mathrm{Sym}_n(f)) = n! \cdot \mathrm{Sym}_n(f)$. -/
theorem symmetrize_symmetrize {n : ℕ} {α A : Type*} [AddCommMonoid A]
    (f : (Fin n → α) → A) (z : Fin n → α) :
    symmetrize (symmetrize f) z = n.factorial • symmetrize f z :=
  symmetrize_of_isSymmetricFn (isSymmetricFn_symmetrize f) z

end Symmetrization

/-! ### Rational Shuffle Seeds -/

section RationalShuffleSeeds

variable {K : Type*} [CommRing K]

/-- Rational shuffle seed numerator $r_{n, m}(q_1, q_2, \zeta; z) = (1 - q_1)^n (1 - q_2)^n
(\prod_{i=0}^{n-1} z_i^{d_{i+1}(n, m)}) \prod_{0 \le i < j < n} \zeta(z_i, z_j)$ over
$K^\times$. -/
@[expose]
def rationalShuffleSeed (q₁ q₂ : K) (ζ : K → K → K) (n : ℕ) (m : ℤ)
    (z : Fin n → Kˣ) : K :=
  (1 - q₁) ^ n * (1 - q₂) ^ n *
    (∏ i : Fin n, ((z i ^ floorStepExponent n m (i.1 + 1) : Kˣ) : K)) *
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ζ (z i : K) (z j : K)

/-- Definitional equality for `EllipticHallAlgebra.rationalShuffleSeed`. -/
lemma rationalShuffleSeed_def (q₁ q₂ : K) (ζ : K → K → K) (n : ℕ) (m : ℤ)
    (z : Fin n → Kˣ) :
    rationalShuffleSeed q₁ q₂ ζ n m z =
      (1 - q₁) ^ n * (1 - q₂) ^ n *
        (∏ i : Fin n, ((z i ^ floorStepExponent n m (i.1 + 1) : Kˣ) : K)) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), ζ (z i : K) (z j : K) :=
  rfl

/-- Symmetrized rational shuffle seed $R_{n, m}(q_1, q_2, \zeta) = \mathrm{Sym}_n(r_{n, m})$. -/
@[expose]
def symmetrizedShuffleSeed (q₁ q₂ : K) (ζ : K → K → K) (n : ℕ) (m : ℤ) :
    (Fin n → Kˣ) → K :=
  symmetrize (rationalShuffleSeed q₁ q₂ ζ n m)

/-- Definitional equality for `EllipticHallAlgebra.symmetrizedShuffleSeed`. -/
lemma symmetrizedShuffleSeed_def (q₁ q₂ : K) (ζ : K → K → K) (n : ℕ) (m : ℤ) :
    symmetrizedShuffleSeed q₁ q₂ ζ n m = symmetrize (rationalShuffleSeed q₁ q₂ ζ n m) := rfl

/-- The symmetrized rational shuffle seed $R_{n, m}(q_1, q_2, \zeta)$ is symmetric. -/
theorem isSymmetricFn_symmetrizedShuffleSeed (q₁ q₂ : K) (ζ : K → K → K) (n : ℕ) (m : ℤ) :
    IsSymmetricFn (symmetrizedShuffleSeed q₁ q₂ ζ n m) :=
  isSymmetricFn_symmetrize (rationalShuffleSeed q₁ q₂ ζ n m)

/-- Slope-shift equivariance for the unsymmetrized rational shuffle seed $r_{n, m}$. -/
theorem rationalShuffleSeed_add_mul (q₁ q₂ : K) (ζ : K → K → K) (n : ℕ) (m k : ℤ)
    (z : Fin n → Kˣ) :
    rationalShuffleSeed q₁ q₂ ζ n (m + k * (n : ℤ)) z =
      rationalShuffleSeed q₁ q₂ ζ n m z * ∏ i : Fin n, ((z i ^ k : Kˣ) : K) := by
  cases n with
  | zero => simp [rationalShuffleSeed_def]
  | succ n' =>
    have hn : 0 < n' + 1 := Nat.succ_pos n'
    simp only [rationalShuffleSeed_def]
    have hprod :
        (∏ i : Fin (n' + 1), ((z i ^ floorStepExponent (n' + 1)
            (m + k * ((n' + 1 : ℕ) : ℤ)) (i.1 + 1) : Kˣ) : K)) =
          (∏ i : Fin (n' + 1), ((z i ^ floorStepExponent (n' + 1) m (i.1 + 1) : Kˣ) : K)) *
            ∏ i : Fin (n' + 1), ((z i ^ k : Kˣ) : K) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [floorStepExponent_add_mul hn m k, zpow_add, Units.val_mul]
    rw [hprod]; ring

/-- Slope-shift equivariance for the symmetrized rational shuffle seed:
$R_{n, m + k n}(q_1, q_2, \zeta; z) = R_{n, m}(q_1, q_2, \zeta; z) \prod_{i=0}^{n-1} z_i^k$. -/
theorem symmetrizedShuffleSeed_add_mul (q₁ q₂ : K) (ζ : K → K → K) (n : ℕ) (m k : ℤ)
    (z : Fin n → Kˣ) :
    symmetrizedShuffleSeed q₁ q₂ ζ n (m + k * (n : ℤ)) z =
      symmetrizedShuffleSeed q₁ q₂ ζ n m z * ∏ i : Fin n, ((z i ^ k : Kˣ) : K) := by
  have hsym : IsSymmetricFn (fun w : Fin n → Kˣ ↦ ∏ i : Fin n, ((w i ^ k : Kˣ) : K)) :=
    fun σ w ↦ Equiv.prod_comp σ fun i ↦ ((w i ^ k : Kˣ) : K)
  have hfun : rationalShuffleSeed q₁ q₂ ζ n (m + k * (n : ℤ)) =
      fun w ↦ rationalShuffleSeed q₁ q₂ ζ n m w * ∏ i : Fin n, ((w i ^ k : Kˣ) : K) :=
    funext fun w ↦ rationalShuffleSeed_add_mul q₁ q₂ ζ n m k w
  rw [symmetrizedShuffleSeed_def, hfun, symmetrize_mul_of_isSymmetricFn hsym,
    ← symmetrizedShuffleSeed_def]

end RationalShuffleSeeds

/-! ### Feigin–Odesskii Shuffle Product and Associativity -/

section ShuffleProduct

/-- Left block inclusion $\iota_L : \mathrm{Fin}\, n \hookrightarrow \mathrm{Fin}(n + n')$. -/
@[expose]
def finBlockLeft (n n' : ℕ) : Fin n → Fin (n + n') := Fin.castAdd n'

/-- Definitional equality for `EllipticHallAlgebra.finBlockLeft`. -/
lemma finBlockLeft_def (n n' : ℕ) : finBlockLeft n n' = Fin.castAdd n' := rfl

/-- Evaluation of `EllipticHallAlgebra.finBlockLeft`. -/
@[simp, grind =]
lemma finBlockLeft_apply (n n' : ℕ) (i : Fin n) : finBlockLeft n n' i = Fin.castAdd n' i := rfl

/-- Right block inclusion $\iota_R : \mathrm{Fin}\, n' \hookrightarrow \mathrm{Fin}(n + n')$. -/
@[expose]
def finBlockRight (n n' : ℕ) : Fin n' → Fin (n + n') := Fin.natAdd n

/-- Definitional equality for `EllipticHallAlgebra.finBlockRight`. -/
lemma finBlockRight_def (n n' : ℕ) : finBlockRight n n' = Fin.natAdd n := rfl

/-- Evaluation of `EllipticHallAlgebra.finBlockRight`. -/
@[simp, grind =]
lemma finBlockRight_apply (n n' : ℕ) (j : Fin n') : finBlockRight n n' j = Fin.natAdd n j := rfl

/-- Index-associativity equivalence $\alpha_{n, n', n''} : \mathrm{Fin}((n + n') + n'') \simeq
\mathrm{Fin}(n + (n' + n''))$. -/
@[expose]
def finAddAssocEquiv (n n' n'' : ℕ) : Fin ((n + n') + n'') ≃ Fin (n + (n' + n'')) :=
  finCongr (Nat.add_assoc n n' n'')

/-- Definitional equality for `EllipticHallAlgebra.finAddAssocEquiv`. -/
lemma finAddAssocEquiv_def (n n' n'' : ℕ) :
    finAddAssocEquiv n n' n'' = finCongr (Nat.add_assoc n n' n'') := rfl

/-- Underlying value of `EllipticHallAlgebra.finAddAssocEquiv`. -/
@[simp, grind =]
lemma val_finAddAssocEquiv (n n' n'' : ℕ) (x : Fin ((n + n') + n'')) :
    (finAddAssocEquiv n n' n'' x).1 = x.1 := rfl

/-- Underlying value of the inverse of `EllipticHallAlgebra.finAddAssocEquiv`. -/
@[simp, grind =]
lemma val_finAddAssocEquiv_symm (n n' n'' : ℕ) (x : Fin (n + (n' + n''))) :
    ((finAddAssocEquiv n n' n'').symm x).1 = x.1 := rfl

variable {K : Type*} [CommSemiring K]

/-- Cross-factor $\Omega_{\zeta, n, n'}(z) = \prod_{i=0}^{n-1}\prod_{j=0}^{n'-1}
\zeta(z_{\iota_L(i)}, z_{\iota_R(j)})$ of the Feigin–Odesskii shuffle product. -/
@[expose]
def shuffleCrossFactor (ζ : K → K → K) (n n' : ℕ) (z : Fin (n + n') → K) : K :=
  ∏ i : Fin n, ∏ j : Fin n', ζ (z (finBlockLeft n n' i)) (z (finBlockRight n n' j))

/-- Definitional equality for `EllipticHallAlgebra.shuffleCrossFactor`. -/
lemma shuffleCrossFactor_def (ζ : K → K → K) (n n' : ℕ) (z : Fin (n + n') → K) :
    shuffleCrossFactor ζ n n' z =
      ∏ i : Fin n, ∏ j : Fin n', ζ (z (finBlockLeft n n' i)) (z (finBlockRight n n' j)) := rfl

/-- The shuffle cross-factor $\Omega_{\zeta, n, n'}$ is invariant under block permutations
$\sigma \oplus \tau \in \mathfrak{S}_n \times \mathfrak{S}_{n'} \hookrightarrow
\mathfrak{S}_{n + n'}$. -/
theorem shuffleCrossFactor_comp_finSumPerm (ζ : K → K → K) {n n' : ℕ}
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin n')) (z : Fin (n + n') → K) :
    shuffleCrossFactor ζ n n' (z ∘ Equiv.Perm.finSumPerm σ τ) = shuffleCrossFactor ζ n n' z := by
  simp only [shuffleCrossFactor_def, Function.comp_apply, finBlockLeft_apply, finBlockRight_apply,
    Equiv.Perm.finSumPerm_apply_castAdd, Equiv.Perm.finSumPerm_apply_natAdd]
  calc
    (∏ i : Fin n, ∏ j : Fin n', ζ (z (Fin.castAdd n' (σ i))) (z (Fin.natAdd n (τ j)))) =
        ∏ i : Fin n, ∏ j : Fin n', ζ (z (Fin.castAdd n' (σ i))) (z (Fin.natAdd n j)) :=
      Finset.prod_congr rfl fun i _ ↦
        Equiv.prod_comp τ fun j ↦ ζ (z (Fin.castAdd n' (σ i))) (z (Fin.natAdd n j))
    _ = ∏ i : Fin n, ∏ j : Fin n', ζ (z (Fin.castAdd n' i)) (z (Fin.natAdd n j)) :=
      Equiv.prod_comp σ fun i ↦ ∏ j : Fin n', ζ (z (Fin.castAdd n' i)) (z (Fin.natAdd n j))

/-- Unsymmetrized pre-shuffle product $(f \star_\zeta g)(z) = f(z \circ \iota_L)\,
g(z \circ \iota_R)\, \Omega_{\zeta, n, n'}(z)$. -/
@[expose]
def preShuffle (ζ : K → K → K) {n n' : ℕ} (f : (Fin n → K) → K) (g : (Fin n' → K) → K)
    (z : Fin (n + n') → K) : K :=
  f (z ∘ finBlockLeft n n') * g (z ∘ finBlockRight n n') * shuffleCrossFactor ζ n n' z

/-- Definitional equality for `EllipticHallAlgebra.preShuffle`. -/
lemma preShuffle_def (ζ : K → K → K) {n n' : ℕ} (f : (Fin n → K) → K) (g : (Fin n' → K) → K)
    (z : Fin (n + n') → K) :
    preShuffle ζ f g z =
      f (z ∘ finBlockLeft n n') * g (z ∘ finBlockRight n n') * shuffleCrossFactor ζ n n' z := rfl

/-- Action of a block permutation $\sigma \oplus \tau$ on `preShuffle`. -/
theorem preShuffle_comp_finSumPerm (ζ : K → K → K) {n n' : ℕ} (f : (Fin n → K) → K)
    (g : (Fin n' → K) → K) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin n'))
    (z : Fin (n + n') → K) :
    preShuffle ζ f g (z ∘ Equiv.Perm.finSumPerm σ τ) =
      f ((z ∘ finBlockLeft n n') ∘ σ) * g ((z ∘ finBlockRight n n') ∘ τ) *
        shuffleCrossFactor ζ n n' z := by
  have hL : (z ∘ Equiv.Perm.finSumPerm σ τ) ∘ finBlockLeft n n' = (z ∘ finBlockLeft n n') ∘ σ :=
    funext fun i ↦ by simp
  have hR : (z ∘ Equiv.Perm.finSumPerm σ τ) ∘ finBlockRight n n' =
      (z ∘ finBlockRight n n') ∘ τ := funext fun j ↦ by simp
  rw [preShuffle_def, hL, hR, shuffleCrossFactor_comp_finSumPerm]

/-- Unnormalized Feigin–Odesskii shuffle product
$f *_\zeta g = \mathrm{Sym}_{n + n'}(f \star_\zeta g)$. -/
@[expose]
def shuffleProd (ζ : K → K → K) {n n' : ℕ} (f : (Fin n → K) → K) (g : (Fin n' → K) → K) :
    (Fin (n + n') → K) → K :=
  symmetrize (preShuffle ζ f g)

/-- Definitional equality for `EllipticHallAlgebra.shuffleProd`. -/
lemma shuffleProd_def (ζ : K → K → K) {n n' : ℕ} (f : (Fin n → K) → K) (g : (Fin n' → K) → K) :
    shuffleProd ζ f g = symmetrize (preShuffle ζ f g) := rfl

/-- The Feigin–Odesskii shuffle product $f *_\zeta g$ is always symmetric. -/
theorem isSymmetricFn_shuffleProd (ζ : K → K → K) {n n' : ℕ} (f : (Fin n → K) → K)
    (g : (Fin n' → K) → K) : IsSymmetricFn (shuffleProd ζ f g) :=
  isSymmetricFn_symmetrize (preShuffle ζ f g)

private lemma finAddAssocEquiv_LL (n n' n'' : ℕ) (i : Fin n) :
    finAddAssocEquiv n n' n'' (finBlockLeft (n + n') n'' (finBlockLeft n n' i)) =
      finBlockLeft n (n' + n'') i := Fin.ext rfl

private lemma finAddAssocEquiv_LR (n n' n'' : ℕ) (j : Fin n') :
    finAddAssocEquiv n n' n'' (finBlockLeft (n + n') n'' (finBlockRight n n' j)) =
      finBlockRight n (n' + n'') (finBlockLeft n' n'' j) := Fin.ext rfl

private lemma finAddAssocEquiv_R (n n' n'' : ℕ) (k : Fin n'') :
    finAddAssocEquiv n n' n'' (finBlockRight (n + n') n'' k) =
      finBlockRight n (n' + n'') (finBlockRight n' n'' k) := Fin.ext (Nat.add_assoc n n' k.1)

private lemma prod_fin_add {M : Type*} [CommMonoid M] (n n' : ℕ) (F : Fin (n + n') → M) :
    (∏ x : Fin (n + n'), F x) =
      (∏ i : Fin n, F (finBlockLeft n n' i)) * (∏ j : Fin n', F (finBlockRight n n' j)) := by
  rw [← Equiv.prod_comp finSumFinEquiv F, Fintype.prod_sum_type]; rfl

/-- Pre-shuffle associativity along `EllipticHallAlgebra.finAddAssocEquiv`:
$((f \star_\zeta g) \star_\zeta h)(z \circ \alpha_{n, n', n''}) =
(f \star_\zeta (g \star_\zeta h))(z)$. -/
theorem preShuffle_assoc (ζ : K → K → K) {n n' n'' : ℕ} (f : (Fin n → K) → K)
    (g : (Fin n' → K) → K) (h : (Fin n'' → K) → K) (z : Fin (n + (n' + n'')) → K) :
    preShuffle ζ (preShuffle ζ f g) h (z ∘ finAddAssocEquiv n n' n'') =
      preShuffle ζ f (preShuffle ζ g h) z := by
  simp only [preShuffle_def, shuffleCrossFactor_def]
  have hf : ((z ∘ finAddAssocEquiv n n' n'') ∘ finBlockLeft (n + n') n'') ∘ finBlockLeft n n' =
      z ∘ finBlockLeft n (n' + n'') :=
    funext fun i ↦ congrArg z (finAddAssocEquiv_LL n n' n'' i)
  have hg : ((z ∘ finAddAssocEquiv n n' n'') ∘ finBlockLeft (n + n') n'') ∘ finBlockRight n n' =
      (z ∘ finBlockRight n (n' + n'')) ∘ finBlockLeft n' n'' :=
    funext fun j ↦ congrArg z (finAddAssocEquiv_LR n n' n'' j)
  have hh : (z ∘ finAddAssocEquiv n n' n'') ∘ finBlockRight (n + n') n'' =
      (z ∘ finBlockRight n (n' + n'')) ∘ finBlockRight n' n'' :=
    funext fun k ↦ congrArg z (finAddAssocEquiv_R n n' n'' k)
  have hA :
      (∏ i : Fin n, ∏ j : Fin n',
          ζ (((z ∘ finAddAssocEquiv n n' n'') ∘ finBlockLeft (n + n') n'') (finBlockLeft n n' i))
            (((z ∘ finAddAssocEquiv n n' n'') ∘ finBlockLeft (n + n') n'')
              (finBlockRight n n' j))) =
        ∏ i : Fin n, ∏ j : Fin n',
          ζ (z (finBlockLeft n (n' + n'') i))
            (z (finBlockRight n (n' + n'') (finBlockLeft n' n'' j))) :=
    Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
      simp only [Function.comp_apply, finAddAssocEquiv_LL, finAddAssocEquiv_LR]
  have hB :
      (∏ x : Fin (n + n'), ∏ k : Fin n'',
          ζ ((z ∘ finAddAssocEquiv n n' n'') (finBlockLeft (n + n') n'' x))
            ((z ∘ finAddAssocEquiv n n' n'') (finBlockRight (n + n') n'' k))) =
        (∏ i : Fin n, ∏ k : Fin n'',
            ζ (z (finBlockLeft n (n' + n'') i))
              (z (finBlockRight n (n' + n'') (finBlockRight n' n'' k)))) *
          (∏ j : Fin n', ∏ k : Fin n'',
            ζ ((z ∘ finBlockRight n (n' + n'')) (finBlockLeft n' n'' j))
              ((z ∘ finBlockRight n (n' + n'')) (finBlockRight n' n'' k))) := by
    rw [prod_fin_add n n']
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ by
        simp only [Function.comp_apply, finAddAssocEquiv_LL, finAddAssocEquiv_R]
    · exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ by
        simp only [Function.comp_apply, finAddAssocEquiv_LR, finAddAssocEquiv_R]
  have hC :
      (∏ i : Fin n, ∏ y : Fin (n' + n''),
          ζ (z (finBlockLeft n (n' + n'') i)) (z (finBlockRight n (n' + n'') y))) =
        (∏ i : Fin n, ∏ j : Fin n',
            ζ (z (finBlockLeft n (n' + n'') i))
              (z (finBlockRight n (n' + n'') (finBlockLeft n' n'' j)))) *
          (∏ i : Fin n, ∏ k : Fin n'',
            ζ (z (finBlockLeft n (n' + n'') i))
              (z (finBlockRight n (n' + n'') (finBlockRight n' n'' k)))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ prod_fin_add n' n'' _
  rw [hf, hg, hh, hA, hB, hC]
  ring

/-- Left symmetrization absorption:
$(\mathrm{Sym}_n(f) *_\zeta g)(z) = n! \cdot (f *_\zeta g)(z)$. -/
theorem shuffleProd_symmetrize_left (ζ : K → K → K) {n n' : ℕ} (f : (Fin n → K) → K)
    (g : (Fin n' → K) → K) (z : Fin (n + n') → K) :
    shuffleProd ζ (symmetrize f) g z = n.factorial • shuffleProd ζ f g z := by
  simp only [shuffleProd_def, symmetrize_apply, preShuffle_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ π : Equiv.Perm (Fin (n + n')),
          f (((z ∘ π) ∘ finBlockLeft n n') ∘ σ) * g ((z ∘ π) ∘ finBlockRight n n') *
            shuffleCrossFactor ζ n n' (z ∘ π)) =
        ∑ π : Equiv.Perm (Fin (n + n')),
          f ((z ∘ π) ∘ finBlockLeft n n') * g ((z ∘ π) ∘ finBlockRight n n') *
            shuffleCrossFactor ζ n n' (z ∘ π) := fun σ ↦
    Fintype.sum_equiv (Equiv.mulRight (Equiv.Perm.finSumPerm σ (1 : Equiv.Perm (Fin n'))))
      _ _ fun π ↦ by
      have hpre := preShuffle_comp_finSumPerm ζ f g σ 1 (z ∘ π)
      rw [preShuffle_def] at hpre
      have hcomp : z ∘ ⇑(π * Equiv.Perm.finSumPerm σ (1 : Equiv.Perm (Fin n'))) =
          (z ∘ π) ∘ Equiv.Perm.finSumPerm σ 1 := rfl
      rw [Equiv.coe_mulRight, hcomp]
      simpa only [Equiv.Perm.coe_one, Function.comp_id] using hpre.symm
  rw [Finset.sum_congr rfl fun σ _ ↦ hinner σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- Right symmetrization absorption:
$(f *_\zeta \mathrm{Sym}_{n'}(g))(z) = n'! \cdot (f *_\zeta g)(z)$. -/
theorem shuffleProd_symmetrize_right (ζ : K → K → K) {n n' : ℕ} (f : (Fin n → K) → K)
    (g : (Fin n' → K) → K) (z : Fin (n + n') → K) :
    shuffleProd ζ f (symmetrize g) z = n'.factorial • shuffleProd ζ f g z := by
  simp only [shuffleProd_def, symmetrize_apply, preShuffle_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ τ : Equiv.Perm (Fin n'),
      (∑ π : Equiv.Perm (Fin (n + n')),
          f ((z ∘ π) ∘ finBlockLeft n n') * g (((z ∘ π) ∘ finBlockRight n n') ∘ τ) *
            shuffleCrossFactor ζ n n' (z ∘ π)) =
        ∑ π : Equiv.Perm (Fin (n + n')),
          f ((z ∘ π) ∘ finBlockLeft n n') * g ((z ∘ π) ∘ finBlockRight n n') *
            shuffleCrossFactor ζ n n' (z ∘ π) := fun τ ↦
    Fintype.sum_equiv (Equiv.mulRight (Equiv.Perm.finSumPerm (1 : Equiv.Perm (Fin n)) τ))
      _ _ fun π ↦ by
      have hpre := preShuffle_comp_finSumPerm ζ f g 1 τ (z ∘ π)
      rw [preShuffle_def] at hpre
      have hcomp : z ∘ ⇑(π * Equiv.Perm.finSumPerm (1 : Equiv.Perm (Fin n)) τ) =
          (z ∘ π) ∘ Equiv.Perm.finSumPerm 1 τ := rfl
      rw [Equiv.coe_mulRight, hcomp]
      simpa only [Equiv.Perm.coe_one, Function.comp_id] using hpre.symm
  rw [Finset.sum_congr rfl fun τ _ ↦ hinner τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- Associativity of the unnormalized Feigin–Odesskii shuffle product:
$(n' + n'')! \cdot ((f *_\zeta g) *_\zeta h)(z \circ \alpha_{n, n', n''}) =
(n + n')! \cdot (f *_\zeta (g *_\zeta h))(z)$. -/
theorem shuffleProd_assoc (ζ : K → K → K) {n n' n'' : ℕ} (f : (Fin n → K) → K)
    (g : (Fin n' → K) → K) (h : (Fin n'' → K) → K) (z : Fin (n + (n' + n'')) → K) :
    (n' + n'').factorial •
        shuffleProd ζ (shuffleProd ζ f g) h (z ∘ finAddAssocEquiv n n' n'') =
      (n + n').factorial • shuffleProd ζ f (shuffleProd ζ g h) z := by
  rw [shuffleProd_def ζ f g, shuffleProd_symmetrize_left, shuffleProd_def ζ g h,
    shuffleProd_symmetrize_right, smul_comm]
  apply congrArg ((n + n').factorial • ·)
  apply congrArg ((n' + n'').factorial • ·)
  simp only [shuffleProd_def, symmetrize_apply]
  refine Fintype.sum_equiv (finAddAssocEquiv n n' n'').permCongr
    (fun σ ↦ preShuffle ζ (preShuffle ζ f g) h ((z ∘ finAddAssocEquiv n n' n'') ∘ σ))
    (fun τ ↦ preShuffle ζ f (preShuffle ζ g h) (z ∘ τ)) fun σ ↦ ?_
  have hcomp : (z ∘ finAddAssocEquiv n n' n'') ∘ σ =
      (z ∘ (finAddAssocEquiv n n' n'').permCongr σ) ∘ finAddAssocEquiv n n' n'' :=
    funext fun x ↦ by simp [Equiv.permCongr_apply]
  rw [hcomp, preShuffle_assoc]

/-- Non-commutativity witness for `EllipticHallAlgebra.shuffleProd` with an asymmetric mixing
kernel $\zeta(x, y) = x$ over $\mathbb{Z}$. -/
theorem exists_shuffleProd_ne_comm :
    ∃ (ζ : ℤ → ℤ → ℤ) (f g : (Fin 1 → ℤ) → ℤ) (z : Fin (1 + 1) → ℤ),
      shuffleProd ζ f g z ≠ shuffleProd ζ g f z := by
  let z : Fin (1 + 1) → ℤ := ![(0 : ℤ), 1]
  refine ⟨fun x _ ↦ x, fun x ↦ x 0, fun _ ↦ 1, z, ?_⟩
  have hL : shuffleProd (fun x _ : ℤ ↦ x) (fun x ↦ x 0) (fun _ ↦ 1) z = 1 := by decide
  have hR : shuffleProd (fun x _ : ℤ ↦ x) (fun _ ↦ 1) (fun x ↦ x 0) z = 0 := by decide
  rw [hL, hR]
  exact one_ne_zero

end ShuffleProduct

/-! ### Burban–Schiffmann Elliptic Hall Realizations and Positive-Slope Half-Subalgebras -/

section BurbanSchiffmannRealization

/-- Predicate asserting that units $q_1, q_2, c_1, c_2 \in A^\times$, a two-sided inverse $u_q$ of
$(q_1 q_2)^{-1} - 1$, and lattice-indexed generator families $P, Q, H : \mathbb{Z}^2 \to A$
satisfy the Burban–Schiffmann elliptic Hall algebra relations in an associative ring $A$:
centrality of $q_1, q_2, c_1, c_2$, normalization $Q(0, 0) = H(0, 0) = 1$, the cleared-denominator
collinear relation, the empty-triangle relation, and the primitive-ray Newton recursions for $Q$
and $H$. -/
@[expose]
def IsEllipticHallRealization {A : Type*} [Ring A] (q₁ q₂ c₁ c₂ : Aˣ) (qInvSubOneInv : A)
    (P Q H : ℤ × ℤ → A) : Prop :=
  (∀ x : A, (q₁ : A) * x = x * (q₁ : A)) ∧
  (∀ x : A, (q₂ : A) * x = x * (q₂ : A)) ∧
  (∀ x : A, (c₁ : A) * x = x * (c₁ : A)) ∧
  (∀ x : A, (c₂ : A) * x = x * (c₂ : A)) ∧
  qInvSubOneInv * ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) = 1 ∧
  ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) * qInvSubOneInv = 1 ∧
  Q (0, 0) = 1 ∧
  H (0, 0) = 1 ∧
  (∀ p p' : ℤ × ℤ, AreCollinearLatticePoints p p' → InUpperHalfPlane p →
    (((((q₁ * q₂)⁻¹ : Aˣ) : A) ^ latticeGcd p) - 1) * ⁅P p, P p'⁆ =
      if p + p' = (0, 0) then
        (latticeGcd p : A) * ellipticHallBoxFactor (q₁ : A) (q₂ : A) (latticeGcd p) *
          (1 - ((c₁ ^ (-p.1) * c₂ ^ (-p.2) : Aˣ) : A))
      else 0) ∧
  (∀ p p' : ℤ × ℤ, IsEmptyLatticeTriangle p p' →
    ⁅P p, P p'⁆ =
      ellipticHallBoxFactor (q₁ : A) (q₂ : A) (triangleGcdFactor p p') * qInvSubOneInv *
        Q (p + p') * emptyTriangleCentralMultiplier c₁ c₂ p p') ∧
  (∀ a : ℤ × ℤ, IsPrimitiveLatticePoint a → ∀ k : ℕ,
    ((k + 1 : ℕ) : A) * Q (((k + 1 : ℕ) : ℤ) • a) =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        (1 - ((((q₁ * q₂)⁻¹ : Aˣ) : A) ^ j)) * P ((j : ℤ) • a) *
          Q ((((k + 1 - j : ℕ) : ℤ)) • a)) ∧
  (∀ a : ℤ × ℤ, IsPrimitiveLatticePoint a → ∀ k : ℕ,
    ((k + 1 : ℕ) : A) * H (((k + 1 : ℕ) : ℤ) • a) =
      ∑ j ∈ Finset.Icc 1 (k + 1), P ((j : ℤ) • a) * H ((((k + 1 - j : ℕ) : ℤ)) • a))

/-- Unfolded characterization of `EllipticHallAlgebra.IsEllipticHallRealization`. -/
lemma isEllipticHallRealization_iff {A : Type*} [Ring A] (q₁ q₂ c₁ c₂ : Aˣ)
    (qInvSubOneInv : A) (P Q H : ℤ × ℤ → A) :
    IsEllipticHallRealization q₁ q₂ c₁ c₂ qInvSubOneInv P Q H ↔
      (∀ x : A, (q₁ : A) * x = x * (q₁ : A)) ∧ (∀ x : A, (q₂ : A) * x = x * (q₂ : A)) ∧
      (∀ x : A, (c₁ : A) * x = x * (c₁ : A)) ∧ (∀ x : A, (c₂ : A) * x = x * (c₂ : A)) ∧
      qInvSubOneInv * ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) = 1 ∧
      ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) * qInvSubOneInv = 1 ∧
      Q (0, 0) = 1 ∧ H (0, 0) = 1 ∧
      (∀ p p' : ℤ × ℤ, AreCollinearLatticePoints p p' → InUpperHalfPlane p →
        (((((q₁ * q₂)⁻¹ : Aˣ) : A) ^ latticeGcd p) - 1) * ⁅P p, P p'⁆ =
          if p + p' = (0, 0) then
            (latticeGcd p : A) * ellipticHallBoxFactor (q₁ : A) (q₂ : A) (latticeGcd p) *
              (1 - ((c₁ ^ (-p.1) * c₂ ^ (-p.2) : Aˣ) : A))
          else 0) ∧
      (∀ p p' : ℤ × ℤ, IsEmptyLatticeTriangle p p' →
        ⁅P p, P p'⁆ =
          ellipticHallBoxFactor (q₁ : A) (q₂ : A) (triangleGcdFactor p p') * qInvSubOneInv *
            Q (p + p') * emptyTriangleCentralMultiplier c₁ c₂ p p') ∧
      (∀ a : ℤ × ℤ, IsPrimitiveLatticePoint a → ∀ k : ℕ,
        ((k + 1 : ℕ) : A) * Q (((k + 1 : ℕ) : ℤ) • a) =
          ∑ j ∈ Finset.Icc 1 (k + 1),
            (1 - ((((q₁ * q₂)⁻¹ : Aˣ) : A) ^ j)) * P ((j : ℤ) • a) *
              Q ((((k + 1 - j : ℕ) : ℤ)) • a)) ∧
      (∀ a : ℤ × ℤ, IsPrimitiveLatticePoint a → ∀ k : ℕ,
        ((k + 1 : ℕ) : A) * H (((k + 1 : ℕ) : ℤ) • a) =
          ∑ j ∈ Finset.Icc 1 (k + 1), P ((j : ℤ) • a) * H ((((k + 1 - j : ℕ) : ℤ)) • a)) :=
  Iff.rfl

/-- In any nontrivial ring $A$, an elliptic Hall realization satisfies $q_1 q_2 \neq 1$. -/
theorem IsEllipticHallRealization.q₁_mul_q₂_ne_one {A : Type*} [Ring A] [Nontrivial A]
    {q₁ q₂ c₁ c₂ : Aˣ} {u : A} {P Q H : ℤ × ℤ → A}
    (h : IsEllipticHallRealization q₁ q₂ c₁ c₂ u P Q H) : q₁ * q₂ ≠ 1 := fun hq ↦ by
  have hmul := h.2.2.2.2.1; rw [hq] at hmul; simp at hmul

/-- The two-sided inverse $u_q$ of $(q_1 q_2)^{-1} - 1$ is central in $A$. -/
theorem IsEllipticHallRealization.qInvSubOneInv_comm {A : Type*} [Ring A]
    {q₁ q₂ c₁ c₂ : Aˣ} {u : A} {P Q H : ℤ × ℤ → A}
    (h : IsEllipticHallRealization q₁ q₂ c₁ c₂ u P Q H) (x : A) : u * x = x * u := by
  have hq : ∀ y : A, ((q₁ * q₂ : Aˣ) : A) * y = y * ((q₁ * q₂ : Aˣ) : A) := fun y ↦ by
    simp only [Units.val_mul, mul_assoc, h.2.1 y, ← mul_assoc (q₁ : A), h.1 y]
  have hqinv : ∀ y : A, (((q₁ * q₂)⁻¹ : Aˣ) : A) * y = y * (((q₁ * q₂)⁻¹ : Aˣ) : A) := fun y ↦ by
    have h1 : (((q₁ * q₂)⁻¹ : Aˣ) : A) * y * ((q₁ * q₂ : Aˣ) : A) = y := by
      rw [mul_assoc, ← hq y, ← mul_assoc, Units.inv_mul, one_mul]
    calc
      (((q₁ * q₂)⁻¹ : Aˣ) : A) * y =
          (((q₁ * q₂)⁻¹ : Aˣ) : A) * y * ((q₁ * q₂ : Aˣ) : A) * (((q₁ * q₂)⁻¹ : Aˣ) : A) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = y * (((q₁ * q₂)⁻¹ : Aˣ) : A) := by rw [h1]
  have hsub : ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) * x = x * ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hqinv x]
  calc
    u * x = u * (x * 1) := by rw [mul_one]
    _ = u * (x * (((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1) * u)) := by rw [h.2.2.2.2.2.1]
    _ = (u * ((((q₁ * q₂)⁻¹ : Aˣ) : A) - 1)) * (x * u) := by
      rw [← mul_assoc x, ← hsub]; simp only [mul_assoc]
    _ = x * u := by rw [h.2.2.2.2.1, one_mul]

private lemma map_emptyTriangleCentralMultiplier {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (c₁ c₂ : Aˣ) {p p' : ℤ × ℤ} (ht : IsEmptyLatticeTriangle p p') :
    f (emptyTriangleCentralMultiplier c₁ c₂ p p') =
      emptyTriangleCentralMultiplier (Units.map (f : A →* B) c₁)
        (Units.map (f : A →* B) c₂) p p' := by
  have hne : p + p' ≠ (0, 0) := fun h0 ↦ by
    have hpos := ht.latticeCross_pos
    rw [eq_neg_of_add_eq_zero_right h0, latticeCross_neg_right, latticeCross_self, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  by_cases hp : InLowerHalfPlane p
  · by_cases hp' : InUpperHalfPlane p'
    · rcases ne_zero_iff_inUpperHalfPlane_or_inLowerHalfPlane.mp hne with hup | hlow
      · rw [emptyTriangleCentralMultiplier_of_inUpperHalfPlane_add c₁ c₂ hp hp' hup,
          emptyTriangleCentralMultiplier_of_inUpperHalfPlane_add _ _ hp hp' hup]
        simp only [map_mul, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
      · rw [emptyTriangleCentralMultiplier_of_inLowerHalfPlane_add c₁ c₂ hp hp' hlow,
          emptyTriangleCentralMultiplier_of_inLowerHalfPlane_add _ _ hp hp' hlow]
        simp only [map_mul, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
    · rw [emptyTriangleCentralMultiplier_of_not_inUpperHalfPlane_right c₁ c₂ hp',
        emptyTriangleCentralMultiplier_of_not_inUpperHalfPlane_right _ _ hp', map_one]
  · rw [emptyTriangleCentralMultiplier_of_not_inLowerHalfPlane_left c₁ c₂ hp,
      emptyTriangleCentralMultiplier_of_not_inLowerHalfPlane_left _ _ hp, map_one]

/-- Pushing an elliptic Hall realization forward along a surjective unital ring homomorphism
$f : A \to B$ preserves all defining relations. -/
theorem IsEllipticHallRealization.map {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Surjective f) {q₁ q₂ c₁ c₂ : Aˣ} {u : A} {P Q H : ℤ × ℤ → A}
    (h : IsEllipticHallRealization q₁ q₂ c₁ c₂ u P Q H) :
    IsEllipticHallRealization (Units.map (f : A →* B) q₁) (Units.map (f : A →* B) q₂)
      (Units.map (f : A →* B) c₁) (Units.map (f : A →* B) c₂) (f u) (f ∘ P) (f ∘ Q) (f ∘ H) := by
  rcases h with ⟨hq₁, hq₂, hc₁, hc₂, huL, huR, hQ0, hH0, hcol, htri, hQrec, hHrec⟩
  have hmap_qinv :
      ((((Units.map (f : A →* B) q₁ * Units.map (f : A →* B) q₂)⁻¹ : Bˣ) : B)) =
        f ((((q₁ * q₂)⁻¹ : Aˣ) : A)) := by rw [← map_mul, ← map_inv]; rfl
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, ?_, ?_, ?_, ?_,
    fun p p' hcp hp ↦ ?_, fun p p' htp ↦ ?_, fun a ha k ↦ ?_, fun a ha k ↦ ?_⟩
  · rcases hf y with ⟨x, rfl⟩; simpa using congrArg f (hq₁ x)
  · rcases hf y with ⟨x, rfl⟩; simpa using congrArg f (hq₂ x)
  · rcases hf y with ⟨x, rfl⟩; simpa using congrArg f (hc₁ x)
  · rcases hf y with ⟨x, rfl⟩; simpa using congrArg f (hc₂ x)
  · rw [hmap_qinv]; simpa using congrArg f huL
  · rw [hmap_qinv]; simpa using congrArg f huR
  · simpa using congrArg f hQ0
  · simpa using congrArg f hH0
  · have hc := congrArg f (hcol p p' hcp hp)
    rw [hmap_qinv]
    simp only [Function.comp_apply, Ring.lie_def, ellipticHallBoxFactor_def, map_mul, map_sub,
      map_pow, map_one, map_natCast, apply_ite f, map_zero] at hc ⊢
    simpa only [← map_zpow, ← map_mul, Units.coe_map, MonoidHom.coe_ofClass] using hc
  · have ht := congrArg f (htri p p' htp)
    simp only [Function.comp_apply, Ring.lie_def, ellipticHallBoxFactor_def, map_mul, map_sub,
      map_pow, map_one, Units.coe_map, MonoidHom.coe_ofClass] at ht ⊢
    rw [map_emptyTriangleCentralMultiplier f c₁ c₂ htp] at ht
    exact ht
  · have hq := congrArg f (hQrec a ha k)
    rw [hmap_qinv]
    simpa only [Function.comp_apply, map_mul, map_sum, map_sub, map_pow, map_one, map_natCast]
      using hq
  · simpa only [Function.comp_apply, map_mul, map_sum, map_natCast] using congrArg f (hHrec a ha k)

/-- Framed-sheaf specialization $(c_1, c_2) = (q^r, 1)$ denominator cancellation in a commutative
ring $A$: the factor $(q^{-d} - 1)$ cancels explicitly from the collinear relation at
$p \in \mathbb{Z}_+^2$, $p' = -p$. -/
theorem IsEllipticHallRealization.collinear_framed_cancel {A : Type*} [CommRing A]
    {q₁ q₂ : Aˣ} {u : A} {P Q H : ℤ × ℤ → A} {r : ℕ}
    (h : IsEllipticHallRealization q₁ q₂ ((q₁ * q₂) ^ (r : ℤ)) 1 u P Q H)
    {p : ℤ × ℤ} (hp : InUpperHalfPlane p) :
    (((((q₁ * q₂)⁻¹ : Aˣ) : A) ^ latticeGcd p) - 1) * ⁅P p, P (-p)⁆ =
      (((((q₁ * q₂)⁻¹ : Aˣ) : A) ^ latticeGcd p) - 1) *
        ((latticeGcd p : A) * ellipticHallBoxFactor (q₁ : A) (q₂ : A) (latticeGcd p) *
          collinearCentralQuotient (q₁ * q₂) (latticeGcd p)
            ((r : ℤ) * (primitiveRayDir p).1)) := by
  have hcol : AreCollinearLatticePoints p (-p) := by
    rw [areCollinearLatticePoints_iff, latticeCross_neg_right, latticeCross_self, neg_zero]
  have hrel := h.2.2.2.2.2.2.2.2.1 p (-p) hcol hp
  have hadd : p + (-p) = (0, 0) := add_neg_cancel p
  have hp1 : p.1 = (latticeGcd p : ℤ) * (primitiveRayDir p).1 := by
    simpa [zsmul_eq_mul] using (congrArg Prod.fst (eq_latticeGcd_smul_primitiveRayDir p)).symm
  have hcancel := collinear_specialization_framed_cancel (q₁ * q₂) r (latticeGcd p)
    (primitiveRayDir p).1 p.2
  have hpow : -p.1 = -(latticeGcd p : ℤ) * (primitiveRayDir p).1 := by rw [hp1]; ring
  simp only [hadd, ↓reduceIte] at hrel
  rw [hpow, hcancel] at hrel
  rw [hrel]; ring

/-- Fock-space specialization $(c_1, c_2) = (1, q^{-1})$ denominator cancellation in a commutative
ring $A$: the factor $(q^{-d} - 1)$ cancels explicitly from the collinear relation at
$p \in \mathbb{Z}_+^2$, $p' = -p$. -/
theorem IsEllipticHallRealization.collinear_fock_cancel {A : Type*} [CommRing A]
    {q₁ q₂ : Aˣ} {u : A} {P Q H : ℤ × ℤ → A}
    (h : IsEllipticHallRealization q₁ q₂ 1 (q₁ * q₂)⁻¹ u P Q H)
    {p : ℤ × ℤ} (hp : InUpperHalfPlane p) :
    (((((q₁ * q₂)⁻¹ : Aˣ) : A) ^ latticeGcd p) - 1) * ⁅P p, P (-p)⁆ =
      (((((q₁ * q₂)⁻¹ : Aˣ) : A) ^ latticeGcd p) - 1) *
        ((latticeGcd p : A) * ellipticHallBoxFactor (q₁ : A) (q₂ : A) (latticeGcd p) *
          collinearCentralQuotient (q₁ * q₂) (latticeGcd p) (-(primitiveRayDir p).2)) := by
  have hcol : AreCollinearLatticePoints p (-p) := by
    rw [areCollinearLatticePoints_iff, latticeCross_neg_right, latticeCross_self, neg_zero]
  have hrel := h.2.2.2.2.2.2.2.2.1 p (-p) hcol hp
  have hadd : p + (-p) = (0, 0) := add_neg_cancel p
  have hp2 : p.2 = (latticeGcd p : ℤ) * (primitiveRayDir p).2 := by
    simpa [zsmul_eq_mul] using (congrArg Prod.snd (eq_latticeGcd_smul_primitiveRayDir p)).symm
  have hcancel := collinear_specialization_fock_cancel (q₁ * q₂) (latticeGcd p) p.1
    (primitiveRayDir p).2
  have hpow : -p.2 = -(latticeGcd p : ℤ) * (primitiveRayDir p).2 := by rw [hp2]; ring
  simp only [hadd, ↓reduceIte] at hrel
  rw [hpow, hcancel] at hrel
  rw [hrel]; ring

/-- The positive-slope half-subalgebra $\mathcal{A}^{(r)} \subset A$ generated over $R$ by all
complete generators $H_p$ with $p = (n, m) \in \mathcal{I}^{(r)}$ ($p \neq (0, 0)$ and
$m > -n r$). -/
@[expose]
def slopeHalfSubalgebra (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (H : ℤ × ℤ → A) (r : ℕ) : Subalgebra R A :=
  Algebra.adjoin R {a : A | ∃ p : ℤ × ℤ, InSlopeHalfAlgebraIndex r p ∧ a = H p}

/-- Definitional equality for `EllipticHallAlgebra.slopeHalfSubalgebra`. -/
lemma slopeHalfSubalgebra_def (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (H : ℤ × ℤ → A) (r : ℕ) :
    slopeHalfSubalgebra R H r =
      Algebra.adjoin R {a : A | ∃ p : ℤ × ℤ, InSlopeHalfAlgebraIndex r p ∧ a = H p} := rfl

/-- Every generator $H_p$ with $p \in \mathcal{I}^{(r)}$ belongs to
`slopeHalfSubalgebra R H r`. -/
theorem generator_mem_slopeHalfSubalgebra (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (H : ℤ × ℤ → A) {r : ℕ} {p : ℤ × ℤ} (hp : InSlopeHalfAlgebraIndex r p) :
    H p ∈ slopeHalfSubalgebra R H r :=
  Algebra.subset_adjoin ⟨p, hp, rfl⟩

/-- Intertwining propagation theorem on $\mathcal{A}^{(r)}$: if an $R$-linear map
$\Gamma : M \toₗ[R] N$ intertwines two $R$-algebra representations
$\Psi : A \toₐ[R] \mathrm{End}_R(M)$ and $\Phi : A \toₐ[R] \mathrm{End}_R(N)$ on every generator
$H_p$ with $p \in \mathcal{I}^{(r)}$, then $\Gamma$ intertwines $\Psi(a)$ and $\Phi(a)$ for all
$a \in \mathcal{A}^{(r)}$. -/
theorem intertwines_slopeHalfSubalgebra_of_generators {R A M N : Type*}
    [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (H : ℤ × ℤ → A) (r : ℕ)
    (Ψ : A →ₐ[R] Module.End R M) (Φ : A →ₐ[R] Module.End R N) (Γ : M →ₗ[R] N)
    (hgen : ∀ p : ℤ × ℤ, InSlopeHalfAlgebraIndex r p → Γ.comp (Ψ (H p)) = (Φ (H p)).comp Γ) :
    ∀ a ∈ slopeHalfSubalgebra R H r, Γ.comp (Ψ a) = (Φ a).comp Γ := by
  let S : Subalgebra R A :=
    { carrier := {a : A | Γ.comp (Ψ a) = (Φ a).comp Γ}
      mul_mem' := fun {a b} ha hb ↦ by
        change Γ.comp (Ψ (a * b)) = (Φ (a * b)).comp Γ
        rw [map_mul, map_mul]
        change Γ.comp ((Ψ a).comp (Ψ b)) = ((Φ a).comp (Φ b)).comp Γ
        rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
      add_mem' := fun {a b} ha hb ↦ by
        change Γ.comp (Ψ (a + b)) = (Φ (a + b)).comp Γ
        rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
      algebraMap_mem' := fun c ↦ by
        change Γ.comp (Ψ (algebraMap R A c)) = (Φ (algebraMap R A c)).comp Γ
        rw [AlgHom.commutes, AlgHom.commutes]; ext x; simp }
  have hle : slopeHalfSubalgebra R H r ≤ S := by
    rw [slopeHalfSubalgebra_def, Algebra.adjoin_le_iff]
    rintro _ ⟨p, hp, rfl⟩; exact hgen p hp
  exact fun a ha ↦ hle ha

private lemma primitive_smul_ne_zero {a : ℤ × ℤ} (ha : IsPrimitiveLatticePoint a)
    {m : ℕ} (hm : 0 < m) : ((m : ℤ) • a) ≠ (0, 0) := fun h0 ↦ by
  have hm0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have ha0 : a = (0, 0) := Prod.ext
    ((mul_eq_zero.mp (by simpa [zsmul_eq_mul] using congrArg Prod.fst h0)).resolve_left hm0)
    ((mul_eq_zero.mp (by simpa [zsmul_eq_mul] using congrArg Prod.snd h0)).resolve_left hm0)
  rw [ha0, isPrimitiveLatticePoint_iff, latticeGcd_zero] at ha
  exact absurd ha (by decide)

private lemma sum_Icc_one_sub_half_pow (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (k + 1),
        (1 - ((1 / 2 : ℚ) ^ j)) * (if k + 1 - j = 0 then (1 : ℚ) else 1 / 2)) =
      ((k + 1 : ℕ) : ℚ) * (1 / 2 : ℚ) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hih_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest :
        (∑ j ∈ Finset.Icc 1 (m + 1),
            (1 - ((1 / 2 : ℚ) ^ j)) * (if m + 2 - j = 0 then (1 : ℚ) else 1 / 2)) =
          (∑ j ∈ Finset.Icc 1 (m + 1), (1 - ((1 / 2 : ℚ) ^ j)) * (1 / 2 : ℚ)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : m + 2 - j ≠ 0 := by have := (Finset.mem_Icc.mp hj).2; omega
        simp [hne]
    rw [hih_split, Finset.sum_insert (by simp)] at ih
    have hih_tail :
        (∑ j ∈ Finset.Icc 1 m,
            (1 - ((1 / 2 : ℚ) ^ j)) * (if m + 1 - j = 0 then (1 : ℚ) else 1 / 2)) =
          ∑ j ∈ Finset.Icc 1 m, (1 - ((1 / 2 : ℚ) ^ j)) * (1 / 2 : ℚ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : m + 1 - j ≠ 0 := by have := (Finset.mem_Icc.mp hj).2; omega
        simp [hne]
    rw [hih_tail] at ih
    simp only [Nat.sub_self, ↓reduceIte, mul_one] at ih ⊢
    rw [hrest, hih_split, Finset.sum_insert (by simp)]
    push_cast at ih ⊢
    have hpow : (1 / 2 : ℚ) ^ (m + 2) = (1 / 2 : ℚ) ^ (m + 1) * (1 / 2 : ℚ) := by ring
    linarith

/-- Existence of an elliptic Hall realization over $\mathbb{Q}$ with $q_1 = 1$, $q_2 = 2$,
$q_1 q_2 \neq 1$, and everywhere-nonzero $P, Q, H$ on $\mathbb{Z}^2 \setminus \{(0, 0)\}$. -/
theorem exists_isEllipticHallRealization :
    ∃ (q₁ q₂ c₁ c₂ : ℚˣ) (u : ℚ) (P Q H : ℤ × ℤ → ℚ),
      q₁ * q₂ ≠ 1 ∧ P (1, 0) ≠ 0 ∧ Q (1, 0) ≠ 0 ∧ H (1, 0) ≠ 0 ∧
        IsEllipticHallRealization q₁ q₂ c₁ c₂ u P Q H := by
  let q₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  refine ⟨1, q₂, 1, 1, -2, fun p ↦ if p = (0, 0) then 0 else 1,
    fun p ↦ if p = (0, 0) then 1 else 1 / 2, fun _ ↦ 1, ?_, by norm_num, by norm_num, by norm_num,
    ?_⟩
  · intro h; have hv := congrArg Units.val h; norm_num [q₂] at hv
  · refine ⟨fun x ↦ mul_comm _ x, fun x ↦ mul_comm _ x, fun x ↦ mul_comm _ x,
      fun x ↦ mul_comm _ x, by norm_num [q₂], by norm_num [q₂], rfl, rfl,
      fun p p' _ _ ↦ ?_, fun p p' _ ↦ ?_, fun a ha k ↦ ?_, fun a ha k ↦ ?_⟩
    · simp only [Ring.lie_def, ellipticHallBoxFactor_def, Units.val_one, one_pow, sub_self,
        zero_mul, mul_zero, ite_self]; ring
    · simp only [Ring.lie_def, ellipticHallBoxFactor_def, Units.val_one, one_pow, sub_self,
        zero_mul]; ring
    · dsimp only
      have hne : (((k + 1 : ℕ) : ℤ) • a) ≠ (0, 0) := primitive_smul_ne_zero ha (Nat.succ_pos k)
      have hqinv : ((((1 * q₂)⁻¹ : ℚˣ) : ℚ)) = 1 / 2 := by norm_num [q₂]
      simp only [hne, ↓reduceIte, hqinv]
      have hsum :
          (∑ j ∈ Finset.Icc 1 (k + 1),
              (1 - (1 / 2 : ℚ) ^ j) *
                (if ((j : ℤ) • a) = (0, 0) then (0 : ℚ) else 1) *
                (if (((k + 1 - j : ℕ) : ℤ) • a) = (0, 0) then (1 : ℚ) else 1 / 2)) =
            ∑ j ∈ Finset.Icc 1 (k + 1),
              (1 - (1 / 2 : ℚ) ^ j) * (if k + 1 - j = 0 then (1 : ℚ) else 1 / 2) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjne := primitive_smul_ne_zero ha (Finset.mem_Icc.mp hj).1
          simp only [hjne, ↓reduceIte, mul_one]
          by_cases h0 : k + 1 - j = 0
          · have h0z : (((k + 1 - j : ℕ) : ℤ) • a) = (0, 0) := by
              rw [h0, Nat.cast_zero, zero_smul]; rfl
            rw [h0z]; simp only [h0, ↓reduceIte]
          · have hne' := primitive_smul_ne_zero ha (Nat.pos_of_ne_zero h0)
            simp only [h0, hne', ↓reduceIte]
      rw [hsum, sum_Icc_one_sub_half_pow]
    · dsimp only
      have hsum :
          (∑ j ∈ Finset.Icc 1 (k + 1),
              (if ((j : ℤ) • a) = (0, 0) then (0 : ℚ) else 1) * (1 : ℚ)) =
            ∑ _j ∈ Finset.Icc 1 (k + 1), (1 : ℚ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjne := primitive_smul_ne_zero ha (Finset.mem_Icc.mp hj).1
          simp only [hjne, ↓reduceIte, mul_one]
      rw [hsum, Finset.sum_const, Nat.card_Icc]; simp

/-- Failure of `EllipticHallAlgebra.IsEllipticHallRealization` over $\mathbb{Q}$ when
$q_1 = q_2 = 1$, since $(q_1 q_2)^{-1} - 1 = 0$ is not invertible. -/
theorem exists_not_isEllipticHallRealization :
    ∃ (q₁ q₂ c₁ c₂ : ℚˣ) (u : ℚ) (P Q H : ℤ × ℤ → ℚ),
      ¬ IsEllipticHallRealization q₁ q₂ c₁ c₂ u P Q H :=
  ⟨1, 1, 1, 1, 0, 0, 0, 0, fun h ↦ h.q₁_mul_q₂_ne_one (mul_one 1)⟩

end BurbanSchiffmannRealization

end EllipticHallAlgebra
