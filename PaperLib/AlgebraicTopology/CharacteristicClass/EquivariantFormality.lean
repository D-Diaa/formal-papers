module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Borel Circle-Equivariant Cohomology and Equivariant Formality

This module develops the polynomial classifying-space cohomology grading $H^*(BS^1; R) = R[u]$
($\deg u = 2$), complex projective Hopf truncations $H^*(\mathbb{CP}^N; R) = R[u]/(u^{N+1})$,
equivariant formality of graded $R$-modules with Euler multiplication and fiber restriction,
iterated division by $u$, and the canonical graded $R$-linear formality decomposition:

1. **Borel $BS^1$ cohomological grading**: Over any semiring $R$, we define the degree-$k$
   coefficient functional `bs1CoeffDeg`, the cohomological degree-$k$ submodule
   `bs1DegreeSubmodule`, and the degree-$k$ generator `uCohomDeg`.
2. **Projective Hopf truncations and transition maps**: Over any commutative ring $R$, we define
   `hopfIdeal`, the truncated polynomial cohomology ring `CPNCohomology`, the surjective quotient
   homomorphism `hopfTruncationHom` with exact kernel `hopfIdeal`, and compatible transition maps
   `hopfTransitionHom` for $N \le M$.
3. **Equivariant formality and graded module decomposition**: Over any associative ring $R$, we
   define the `Prop` typeclass `IsEquivariantlyFormal`, its section constructor, the unique
   degree-lowering division operator `divU`, iterated operators `mulUPow` and `divUPow`, component
   projections `decompComponent`, biorthogonality, reconstruction `formalityReconstruct`, and the
   canonical $R$-linear isomorphism `equivariantFormalityEquiv`.
4. **Classifying-space point fibration and non-vacuity witnesses**: We prove equivariant formality
   of the classifying-space point fibration on $H^*(BS^1; R)$ and of the coordinate-shift graded
   module over any $R$-module $M$, together with `[Nontrivial]` positive and zero-map negative
   witnesses.

## Main declarations

- `AlgebraicTopology.bs1CoeffDeg`, `AlgebraicTopology.bs1DegreeSubmodule`,
  `AlgebraicTopology.uCohomDeg`: Borel $BS^1$ degree-$k$ coefficient extraction, homogeneous
  submodules, and canonical monomial generators.
- `AlgebraicTopology.hopfIdeal`, `AlgebraicTopology.CPNCohomology`,
  `AlgebraicTopology.hopfTruncationHom`, `AlgebraicTopology.hopfTransitionHom`: Hopf ideals
  $(u^{N+1})$, truncated projective cohomology rings, and truncation/transition homomorphisms.
- `AlgebraicTopology.IsEquivariantlyFormal`, `AlgebraicTopology.divU`,
  `AlgebraicTopology.mulUPow`, `AlgebraicTopology.divUPow`,
  `AlgebraicTopology.equivariantFormalityEquiv`: equivariant formality class, division by $u$,
  iterated shifts, and the canonical $R$-linear equivalence
  $(\forall j : \mathrm{Fin}(k / 2 + 1), H (k - 2 * j.\mathrm{val})) \simeq_R E^k$.
- `AlgebraicTopology.instIsEquivariantlyFormalBS1Point`,
  `AlgebraicTopology.bs1PointFormalityEquiv`,
  `AlgebraicTopology.instIsEquivariantlyFormalCoordShift`,
  `AlgebraicTopology.not_isEquivariantlyFormal_zero_mulU`,
  `AlgebraicTopology.not_isEquivariantlyFormal_zero_fStar`: classifying-space point fibration
  formality and nontrivial positive/negative witnesses.
-/

@[expose] public section

namespace AlgebraicTopology

open Polynomial

section BorelBS1Grading

variable {R : Type*} [Semiring R]

/-- Degree-$k$ coefficient extraction map $c_k : R[X] \to_R R$ on $H^*(BS^1; R) = R[u]$ ($\deg u =
2$), extracting `p.coeff (k / 2)` for even $k$ and vanishing for odd $k$. -/
noncomputable def bs1CoeffDeg (k : ℕ) : Polynomial R →ₗ[R] R :=
  if k % 2 = 0 then lcoeff R (k / 2) else 0

/-- Definitional expansion of `bs1CoeffDeg`. -/
lemma bs1CoeffDeg_def (k : ℕ) :
    bs1CoeffDeg (R := R) k = if k % 2 = 0 then lcoeff R (k / 2) else 0 := rfl

/-- Evaluation of `bs1CoeffDeg k` on a polynomial $p \in R[X]$. -/
@[simp, grind =]
lemma bs1CoeffDeg_apply (k : ℕ) (p : Polynomial R) :
    bs1CoeffDeg (R := R) k p = if k % 2 = 0 then p.coeff (k / 2) else 0 := by
  rw [bs1CoeffDeg_def]; split_ifs <;> rfl

/-- Cohomological degree-$k$ submodule $H^k(BS^1; R) \le R[X]$, spanned by $X^{k/2}$ when $k$ is
even and equal to $\bot$ when $k$ is odd. -/
noncomputable def bs1DegreeSubmodule (k : ℕ) : Submodule R (Polynomial R) :=
  if k % 2 = 0 then LinearMap.range (monomial (k / 2)) else ⊥

/-- Definitional expansion of `bs1DegreeSubmodule`. -/
lemma bs1DegreeSubmodule_def (k : ℕ) :
    bs1DegreeSubmodule (R := R) k =
      if k % 2 = 0 then LinearMap.range (monomial (k / 2)) else ⊥ := rfl

/-- Even-degree value of `bs1DegreeSubmodule k` as the range of `monomial (k / 2)`. -/
@[simp, grind =]
lemma bs1DegreeSubmodule_even (k : ℕ) (hk : k % 2 = 0) :
    bs1DegreeSubmodule (R := R) k = LinearMap.range (monomial (k / 2)) := by
  simp [bs1DegreeSubmodule_def, hk]

/-- Odd-degree vanishing of `bs1DegreeSubmodule k`. -/
@[simp, grind =]
lemma bs1DegreeSubmodule_odd (k : ℕ) (hk : k % 2 ≠ 0) :
    bs1DegreeSubmodule (R := R) k = ⊥ := by simp [bs1DegreeSubmodule_def, hk]

/-- Canonical cohomological degree-$k$ generator $u_{(k)} = X^{k/2} \in R[X]$ for even $k$ and $0$
for odd $k$. -/
noncomputable def uCohomDeg (k : ℕ) : Polynomial R :=
  if k % 2 = 0 then (X : Polynomial R) ^ (k / 2) else 0

/-- Definitional expansion of `uCohomDeg`. -/
lemma uCohomDeg_def (k : ℕ) :
    uCohomDeg (R := R) k = if k % 2 = 0 then (X : Polynomial R) ^ (k / 2) else 0 := rfl

/-- Even-degree value of `uCohomDeg k` as $X^{k/2}$. -/
@[simp, grind =]
lemma uCohomDeg_even (k : ℕ) (hk : k % 2 = 0) :
    uCohomDeg (R := R) k = (X : Polynomial R) ^ (k / 2) := by simp [uCohomDeg_def, hk]

/-- Odd-degree vanishing of `uCohomDeg k`. -/
@[simp, grind =]
lemma uCohomDeg_odd (k : ℕ) (hk : k % 2 ≠ 0) : uCohomDeg (R := R) k = 0 := by
  simp [uCohomDeg_def, hk]

/-- For every $k \in \mathbb{N}$, `uCohomDeg k` belongs to `bs1DegreeSubmodule k`. -/
theorem uCohomDeg_mem_bs1DegreeSubmodule (k : ℕ) :
    uCohomDeg (R := R) k ∈ bs1DegreeSubmodule (R := R) k := by
  rw [uCohomDeg_def, bs1DegreeSubmodule_def]
  split_ifs with hk
  · exact ⟨1, Polynomial.monomial_one_right_eq_X_pow (k / 2)⟩
  · simp

end BorelBS1Grading

section HopfTruncations

variable {R : Type*} [CommRing R]

/-- The Hopf ideal $I_N = (X^{N+1}) \triangleleft R[X]$ cutting out $H^*(\mathbb{CP}^N; R)$. -/
noncomputable def hopfIdeal (N : ℕ) : Ideal (Polynomial R) :=
  Ideal.span {(X : Polynomial R) ^ (N + 1)}

/-- Definitional expansion of `hopfIdeal`. -/
lemma hopfIdeal_def (N : ℕ) :
    hopfIdeal (R := R) N = Ideal.span {(X : Polynomial R) ^ (N + 1)} := rfl

/-- Membership criterion $p \in I_N \iff X^{N+1} \mid p$. -/
@[simp, grind =]
lemma mem_hopfIdeal_iff (N : ℕ) (p : Polynomial R) :
    p ∈ hopfIdeal (R := R) N ↔ (X : Polynomial R) ^ (N + 1) ∣ p := Ideal.mem_span_singleton

variable (R) in
/-- Truncated projective cohomology ring $H^*(\mathbb{CP}^N; R) = R[X] / I_N$. -/
abbrev CPNCohomology (N : ℕ) : Type _ := Polynomial R ⧸ hopfIdeal (R := R) N

/-- Hopf truncation quotient homomorphism $\pi_N^* : R[X] \to H^*(\mathbb{CP}^N; R)$. -/
noncomputable def hopfTruncationHom (N : ℕ) : Polynomial R →+* CPNCohomology R N :=
  Ideal.Quotient.mk (hopfIdeal N)

/-- Definitional expansion of `hopfTruncationHom`. -/
lemma hopfTruncationHom_def (N : ℕ) :
    hopfTruncationHom (R := R) N = Ideal.Quotient.mk (hopfIdeal N) := rfl

/-- Evaluation of `hopfTruncationHom N` as the quotient projection modulo `hopfIdeal N`. -/
@[simp, grind =]
lemma hopfTruncationHom_apply (N : ℕ) (p : Polynomial R) :
    hopfTruncationHom (R := R) N p = Ideal.Quotient.mk (hopfIdeal N) p := rfl

/-- Hopf transition ring homomorphism $\pi_{M,N}^* : H^*(\mathbb{CP}^M; R) \to H^*(\mathbb{CP}^N;
R)$ for $N \le M$. -/
noncomputable def hopfTransitionHom {N M : ℕ} (hNM : N ≤ M) :
    CPNCohomology R M →+* CPNCohomology R N :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow (X : Polynomial R) (Nat.add_le_add_right hNM 1)))

/-- Definitional expansion of `hopfTransitionHom`. -/
lemma hopfTransitionHom_def {N M : ℕ} (hNM : N ≤ M) :
    hopfTransitionHom (R := R) hNM =
      Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
        (pow_dvd_pow (X : Polynomial R) (Nat.add_le_add_right hNM 1))) := rfl

/-- Surjectivity of $\pi_N^* : R[X] \to H^*(\mathbb{CP}^N; R)$. -/
theorem hopfTruncationHom_surjective (N : ℕ) :
    Function.Surjective (hopfTruncationHom (R := R) N) := Ideal.Quotient.mk_surjective

/-- Exact kernel identification $\ker(\pi_N^*) = I_N$. -/
@[simp, grind =]
theorem ker_hopfTruncationHom (N : ℕ) :
    RingHom.ker (hopfTruncationHom (R := R) N) = hopfIdeal N := Ideal.mk_ker

/-- Compatibility $\pi_{M,N}^* \circ \pi_M^* = \pi_N^*$ whenever $N \le M$. -/
@[simp, grind =]
theorem hopfTransitionHom_comp_truncation {N M : ℕ} (hNM : N ≤ M) :
    (hopfTransitionHom (R := R) hNM).comp (hopfTruncationHom M) = hopfTruncationHom N :=
  Ideal.Quotient.factor_comp_mk _

/-- Action of `hopfTransitionHom` on a quotient class modulo `hopfIdeal M`. -/
@[simp, grind =]
theorem hopfTransitionHom_mk {N M : ℕ} (hNM : N ≤ M) (p : Polynomial R) :
    hopfTransitionHom (R := R) hNM (Ideal.Quotient.mk (hopfIdeal M) p) =
      Ideal.Quotient.mk (hopfIdeal N) p := rfl

/-- Reflexivity $\pi_{N,N}^* = \mathrm{id}$ for Hopf transition homomorphisms. -/
@[simp, grind =]
theorem hopfTransitionHom_refl (N : ℕ) :
    hopfTransitionHom (R := R) (le_refl N) = RingHom.id (CPNCohomology R N) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- Transitivity $\pi_{M,N}^* \circ \pi_{K,M}^* = \pi_{K,N}^*$ for $N \le M \le K$. -/
@[simp, grind =]
theorem hopfTransitionHom_comp {N M K : ℕ} (hNM : N ≤ M) (hMK : M ≤ K) :
    (hopfTransitionHom (R := R) hNM).comp (hopfTransitionHom (R := R) hMK) =
      hopfTransitionHom (R := R) (hNM.trans hMK) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)

end HopfTruncations

section EquivariantFormality

variable {R : Type*} [Ring R]
variable {E H : ℕ → Type*} [∀ k, AddCommGroup (E k)] [∀ k, Module R (E k)]
  [∀ k, AddCommGroup (H k)] [∀ k, Module R (H k)]

/-- Typeclass asserting that graded $R$-linear Euler multiplication maps `mulU k : E k →ₗ[R]
E (k + 2)` and fiber restrictions `fStar k : E k →ₗ[R] H k` form an equivariantly formal system:
every `mulU k` is injective, every `fStar k` is surjective, `ker (fStar (k + 2)) = range (mulU k)`,
and `ker (fStar 0) = ker (fStar 1) = ⊥`. -/
class IsEquivariantlyFormal (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    (fStar : ∀ k, E k →ₗ[R] H k) : Prop where
  /-- Injectivity of Euler multiplication `mulU k` in every degree `k`. -/
  mulU_injective : ∀ k, Function.Injective (mulU k)
  /-- Surjectivity of fiber restriction `fStar k` in every degree `k`. -/
  fStar_surjective : ∀ k, Function.Surjective (fStar k)
  /-- Exactness `ker (fStar (k + 2)) = range (mulU k)` for all `k`. -/
  ker_fStar_add_two : ∀ k, LinearMap.ker (fStar (k + 2)) = LinearMap.range (mulU k)
  /-- Triviality of `ker (fStar 0)`. -/
  ker_fStar_zero : LinearMap.ker (fStar 0) = ⊥
  /-- Triviality of `ker (fStar 1)`. -/
  ker_fStar_one : LinearMap.ker (fStar 1) = ⊥

/-- Characterization of `IsEquivariantlyFormal mulU fStar` by its five defining axioms. -/
@[simp, grind =]
lemma isEquivariantlyFormal_iff (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    (fStar : ∀ k, E k →ₗ[R] H k) :
    IsEquivariantlyFormal mulU fStar ↔
      (∀ k, Function.Injective (mulU k)) ∧
      (∀ k, Function.Surjective (fStar k)) ∧
      (∀ k, LinearMap.ker (fStar (k + 2)) = LinearMap.range (mulU k)) ∧
      LinearMap.ker (fStar 0) = ⊥ ∧
      LinearMap.ker (fStar 1) = ⊥ :=
  ⟨fun h ↦ ⟨h.mulU_injective, h.fStar_surjective, h.ker_fStar_add_two,
    h.ker_fStar_zero, h.ker_fStar_one⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Constructor for `IsEquivariantlyFormal` from an $R$-linear section family $s_k$ of $f^*_k$. -/
theorem IsEquivariantlyFormal.of_section {mulU : ∀ k, E k →ₗ[R] E (k + 2)}
    {fStar : ∀ k, E k →ₗ[R] H k} (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id)
    (hmulU : ∀ k, Function.Injective (mulU k))
    (hker : ∀ k, LinearMap.ker (fStar (k + 2)) = LinearMap.range (mulU k))
    (hker0 : LinearMap.ker (fStar 0) = ⊥) (hker1 : LinearMap.ker (fStar 1) = ⊥) :
    IsEquivariantlyFormal mulU fStar :=
  ⟨hmulU, fun k y ↦ ⟨s k y, DFunLike.congr_fun (hs k) y⟩, hker, hker0, hker1⟩

/-- Under `IsEquivariantlyFormal`, fiber restriction annihilates the image of `mulU`. -/
theorem IsEquivariantlyFormal.fStar_mulU {mulU : ∀ k, E k →ₗ[R] E (k + 2)}
    {fStar : ∀ k, E k →ₗ[R] H k} (hf : IsEquivariantlyFormal mulU fStar) (k : ℕ) (x : E k) :
    fStar (k + 2) (mulU k x) = 0 := by
  rw [← LinearMap.mem_ker, hf.ker_fStar_add_two]
  exact LinearMap.mem_range_self (mulU k) x

/-- Degree-lowering division operator $D_k : E^{k+2} \to_R E^k$ sending $x$ to the unique element
satisfying $L_k(D_k(x)) = x - s_{k+2}(f^*_{k+2}(x))$. -/
noncomputable def divU (mulU : ∀ k, E k →ₗ[R] E (k + 2)) {fStar : ∀ k, E k →ₗ[R] H k}
    [hf : IsEquivariantlyFormal mulU fStar] (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k : ℕ) : E (k + 2) →ₗ[R] E k :=
  (LinearEquiv.ofInjective (mulU k) (hf.mulU_injective k)).symm.toLinearMap.comp
    ((LinearMap.id - (s (k + 2)).comp (fStar (k + 2))).codRestrict (LinearMap.range (mulU k))
      fun x ↦ by
        rw [← hf.ker_fStar_add_two, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.comp_apply, map_sub, ← LinearMap.comp_apply, hs (k + 2), LinearMap.id_apply,
          sub_self])

/-- Definitional expansion of `divU`. -/
lemma divU_def (mulU : ∀ k, E k →ₗ[R] E (k + 2)) {fStar : ∀ k, E k →ₗ[R] H k}
    [hf : IsEquivariantlyFormal mulU fStar] (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k : ℕ) :
    divU mulU s hs k =
      (LinearEquiv.ofInjective (mulU k) (hf.mulU_injective k)).symm.toLinearMap.comp
        ((LinearMap.id - (s (k + 2)).comp (fStar (k + 2))).codRestrict (LinearMap.range (mulU k))
          fun x ↦ by
            rw [← hf.ker_fStar_add_two, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
              LinearMap.comp_apply, map_sub, ← LinearMap.comp_apply, hs (k + 2),
              LinearMap.id_apply, sub_self]) := rfl

/-- Defining relation $L_k(D_k(x)) = x - s_{k+2}(f^*_{k+2}(x))$. -/
@[simp, grind =]
theorem mulU_divU (mulU : ∀ k, E k →ₗ[R] E (k + 2)) {fStar : ∀ k, E k →ₗ[R] H k}
    [IsEquivariantlyFormal mulU fStar] (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k : ℕ) (x : E (k + 2)) :
    mulU k (divU mulU s hs k x) = x - s (k + 2) (fStar (k + 2) x) := by
  simp only [divU_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.ofInjective_symm_apply, LinearMap.codRestrict_apply, LinearMap.sub_apply,
    LinearMap.id_apply]

/-- Left-inverse law $D_k(L_k(y)) = y$. -/
@[simp, grind =]
theorem divU_mulU (mulU : ∀ k, E k →ₗ[R] E (k + 2)) {fStar : ∀ k, E k →ₗ[R] H k}
    [hf : IsEquivariantlyFormal mulU fStar] (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k : ℕ) (y : E k) :
    divU mulU s hs k (mulU k y) = y := by
  apply hf.mulU_injective k
  rw [mulU_divU, hf.fStar_mulU, map_zero, sub_zero]

/-- Single degree-$2$ upward Euler multiplication step $E^a \to_R E^b$ when $a + 2 = b$. -/
def mulUStep (mulU : ∀ m, E m →ₗ[R] E (m + 2)) (a b : ℕ) : E a →ₗ[R] E b :=
  if h : a + 2 = b then h ▸ mulU a else 0

/-- Definitional expansion of `mulUStep`. -/
lemma mulUStep_def (mulU : ∀ m, E m →ₗ[R] E (m + 2)) (a b : ℕ) :
    mulUStep mulU a b = if h : a + 2 = b then h ▸ mulU a else 0 := rfl

/-- Evaluation of `mulUStep mulU` on the matching degree pair $(a, a + 2)$. -/
@[simp, grind =]
lemma mulUStep_of_add_two (mulU : ∀ m, E m →ₗ[R] E (m + 2)) (a : ℕ) :
    mulUStep mulU a (a + 2) = mulU a := by simp [mulUStep_def]

/-- Single degree-$2$ downward division step $E^a \to_R E^b$ when $b + 2 = a$. -/
def divUStep (d : ∀ m, E (m + 2) →ₗ[R] E m) (a b : ℕ) : E a →ₗ[R] E b :=
  if h : b + 2 = a then h ▸ d b else 0

/-- Definitional expansion of `divUStep`. -/
lemma divUStep_def (d : ∀ m, E (m + 2) →ₗ[R] E m) (a b : ℕ) :
    divUStep d a b = if h : b + 2 = a then h ▸ d b else 0 := rfl

/-- Evaluation of `divUStep d` on the matching degree pair $(a + 2, a)$. -/
@[simp, grind =]
lemma divUStep_of_add_two (d : ∀ m, E (m + 2) →ₗ[R] E m) (a : ℕ) :
    divUStep d (a + 2) a = d a := by simp [divUStep_def]

private lemma divUStep_mulUStep (mulU : ∀ k, E k →ₗ[R] E (k + 2)) {fStar : ∀ k, E k →ₗ[R] H k}
    [IsEquivariantlyFormal mulU fStar] (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) {a b : ℕ} (h : a + 2 = b) (x : E a) :
    divUStep (divU mulU s hs) b a (mulUStep mulU a b x) = x := by
  subst h; simp

private lemma divUStep_section (mulU : ∀ k, E k →ₗ[R] E (k + 2)) {fStar : ∀ k, E k →ₗ[R] H k}
    [hf : IsEquivariantlyFormal mulU fStar] (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) {a b : ℕ} (h : a + 2 = b) (y : H b) :
    divUStep (divU mulU s hs) b a (s b y) = 0 := by
  subst h
  rw [divUStep_of_add_two]
  apply hf.mulU_injective a
  have hfs : fStar (a + 2) (s (a + 2) y) = y := DFunLike.congr_fun (hs (a + 2)) y
  rw [mulU_divU, hfs, sub_self, map_zero]

private lemma section_fStar_add_mulUStep_divUStep (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id)
    {a b : ℕ} (h : a + 2 = b) (x : E b) :
    s b (fStar b x) + mulUStep mulU a b (divUStep (divU mulU s hs) b a x) = x := by
  subst h; simp

/-- Iterated Euler multiplication $L^{(k,j)} : E^{k-2j} \to_R E^k$. -/
def mulUPow (mulU : ∀ m, E m →ₗ[R] E (m + 2)) (k : ℕ) : ∀ j : ℕ, E (k - 2 * j) →ₗ[R] E k
  | 0 => LinearMap.id
  | j + 1 => (mulUPow mulU k j).comp (mulUStep mulU (k - 2 * (j + 1)) (k - 2 * j))

/-- Zero-step iterated Euler multiplication is the identity map on $E^k$. -/
@[simp, grind =]
lemma mulUPow_zero (mulU : ∀ m, E m →ₗ[R] E (m + 2)) (k : ℕ) :
    mulUPow mulU k 0 = LinearMap.id := rfl

/-- Inductive step of iterated Euler multiplication `mulUPow mulU k (j + 1)`. -/
@[simp, grind =]
lemma mulUPow_succ (mulU : ∀ m, E m →ₗ[R] E (m + 2)) (k j : ℕ) :
    mulUPow mulU k (j + 1) =
      (mulUPow mulU k j).comp (mulUStep mulU (k - 2 * (j + 1)) (k - 2 * j)) := rfl

/-- Iterated division operator $D^{(k,j)} : E^k \to_R E^{k-2j}$. -/
def divUPow (d : ∀ m, E (m + 2) →ₗ[R] E m) (k : ℕ) : ∀ j : ℕ, E k →ₗ[R] E (k - 2 * j)
  | 0 => LinearMap.id
  | j + 1 => (divUStep d (k - 2 * j) (k - 2 * (j + 1))).comp (divUPow d k j)

/-- Zero-step iterated division is the identity map on $E^k$. -/
@[simp, grind =]
lemma divUPow_zero (d : ∀ m, E (m + 2) →ₗ[R] E m) (k : ℕ) : divUPow d k 0 = LinearMap.id := rfl

/-- Inductive step of iterated division `divUPow d k (j + 1)`. -/
@[simp, grind =]
lemma divUPow_succ (d : ∀ m, E (m + 2) →ₗ[R] E m) (k j : ℕ) :
    divUPow d k (j + 1) = (divUStep d (k - 2 * j) (k - 2 * (j + 1))).comp (divUPow d k j) := rfl

/-- Left-inverse identity $D^{(k,j)}(L^{(k,j)}(y)) = y$ for $j \le k / 2$. -/
@[simp, grind =]
theorem divUPow_mulUPow (mulU : ∀ k, E k →ₗ[R] E (k + 2)) {fStar : ∀ k, E k →ₗ[R] H k}
    [IsEquivariantlyFormal mulU fStar] (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k j : ℕ) (hj : j ≤ k / 2)
    (y : E (k - 2 * j)) :
    divUPow (divU mulU s hs) k j (mulUPow mulU k j y) = y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [divUPow_succ, mulUPow_succ, LinearMap.comp_apply]
    rw [ih (by omega), divUStep_mulUStep mulU s hs (by omega)]

/-- Component projection $\pi_{k,j} = f^*_{k-2j} \circ D^{(k,j)} : E^k \to_R H^{k-2j}$. -/
noncomputable def decompComponent (mulU : ∀ k, E k →ₗ[R] E (k + 2)) {fStar : ∀ k, E k →ₗ[R] H k}
    [IsEquivariantlyFormal mulU fStar] (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k j : ℕ) : E k →ₗ[R] H (k - 2 * j) :=
  (fStar (k - 2 * j)).comp (divUPow (divU mulU s hs) k j)

/-- Definitional expansion of `decompComponent`. -/
lemma decompComponent_def (mulU : ∀ k, E k →ₗ[R] E (k + 2)) {fStar : ∀ k, E k →ₗ[R] H k}
    [IsEquivariantlyFormal mulU fStar] (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k j : ℕ) :
    decompComponent mulU s hs k j = (fStar (k - 2 * j)).comp (divUPow (divU mulU s hs) k j) := rfl

/-- Evaluation of `decompComponent` at $x \in E^k$. -/
@[simp, grind =]
lemma decompComponent_apply (mulU : ∀ k, E k →ₗ[R] E (k + 2)) {fStar : ∀ k, E k →ₗ[R] H k}
    [IsEquivariantlyFormal mulU fStar] (s : ∀ k, H k →ₗ[R] E k)
    (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k j : ℕ) (x : E k) :
    decompComponent mulU s hs k j x = fStar (k - 2 * j) (divUPow (divU mulU s hs) k j x) := rfl

/-- Diagonal biorthogonality $\pi_{k,j}(L^{(k,j)}(s_{k-2j}(\alpha))) = \alpha$ for $j \le k / 2$. -/
theorem decompComponent_mulUPow_self (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id)
    (k j : ℕ) (hj : j ≤ k / 2) (α : H (k - 2 * j)) :
    decompComponent mulU s hs k j (mulUPow mulU k j (s (k - 2 * j) α)) = α := by
  rw [decompComponent_apply, divUPow_mulUPow mulU s hs k j hj]
  exact DFunLike.congr_fun (hs (k - 2 * j)) α

private lemma exists_mulUPow_eq_succ_of_lt (mulU : ∀ m, E m →ₗ[R] E (m + 2)) (k i j : ℕ)
    (hij : i < j) (y : E (k - 2 * j)) :
    ∃ z : E (k - 2 * (i + 1)),
      mulUPow mulU k j y = mulUPow mulU k i (mulUStep mulU (k - 2 * (i + 1)) (k - 2 * i) z) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact ⟨y, rfl⟩
    · exact ih hlt (mulUStep mulU (k - 2 * (j + 1)) (k - 2 * j) y)

/-- Off-diagonal biorthogonality $\pi_{k,i}(L^{(k,j)}(s_{k-2j}(\alpha))) = 0$ for $i \ne j$ and
$i, j \le k / 2$. -/
theorem decompComponent_mulUPow_ne (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [hf : IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id)
    (k i j : ℕ) (hi : i ≤ k / 2) (hj : j ≤ k / 2) (hne : i ≠ j) (α : H (k - 2 * j)) :
    decompComponent mulU s hs k i (mulUPow mulU k j (s (k - 2 * j) α)) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨z, hz⟩ := exists_mulUPow_eq_succ_of_lt mulU k i j hlt (s (k - 2 * j) α)
    rw [hz, decompComponent_apply, divUPow_mulUPow mulU s hs k i hi]
    have hstep : (k - 2 * (i + 1)) + 2 = k - 2 * i := by omega
    clear hz; revert z; rw [← hstep]; intro z
    rw [mulUStep_of_add_two, hf.fStar_mulU]
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - (j + 1), by omega⟩
    rw [decompComponent_apply]
    have hzero : ∀ m, j + 1 ≤ m → m ≤ k / 2 →
        divUPow (divU mulU s hs) k m (mulUPow mulU k j (s (k - 2 * j) α)) = 0 := by
      intro m hm1 hm2
      induction m with
      | zero => omega
      | succ m ih =>
        rw [divUPow_succ, LinearMap.comp_apply]
        rcases eq_or_lt_of_le hm1 with hmj | hlt
        · cases Nat.succ.inj hmj
          rw [divUPow_mulUPow mulU s hs k j hj, divUStep_section mulU s hs (by omega)]
        · rw [ih (Nat.le_of_lt_succ hlt) (by omega), map_zero]
    rw [hzero (j + 1 + d) (by omega) hi, map_zero]

/-- Unified Kronecker-delta biorthogonality for $\pi_{k,i}(L^{(k,j)}(s_{k-2j}(\alpha)))$. -/
theorem decompComponent_mulUPow_section (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id)
    (k : ℕ) (i j : Fin (k / 2 + 1)) (α : H (k - 2 * j.val)) :
    decompComponent mulU s hs k i.val (mulUPow mulU k j.val (s (k - 2 * j.val) α)) =
      if h : i = j then h ▸ α else 0 := by
  split_ifs with h
  · subst h
    exact decompComponent_mulUPow_self mulU s hs k i.val (Nat.le_of_lt_succ i.isLt) α
  · exact decompComponent_mulUPow_ne mulU s hs k i.val j.val
      (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne h) α

/-- Decomposition map $\Psi_k : E^k \to_R \prod_{j=0}^{\lfloor k/2 \rfloor} H^{k-2j}$. -/
noncomputable def equivariantDecomp (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k : ℕ) :
    E k →ₗ[R] ∀ j : Fin (k / 2 + 1), H (k - 2 * j.val) :=
  LinearMap.pi fun j ↦ decompComponent mulU s hs k j.val

/-- Definitional expansion of `equivariantDecomp`. -/
lemma equivariantDecomp_def (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k : ℕ) :
    equivariantDecomp mulU s hs k = LinearMap.pi fun j ↦ decompComponent mulU s hs k j.val := rfl

/-- Coordinate evaluation of `equivariantDecomp` at $x \in E^k$ and index $j$. -/
@[simp, grind =]
lemma equivariantDecomp_apply (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id)
    (k : ℕ) (x : E k) (j : Fin (k / 2 + 1)) :
    equivariantDecomp mulU s hs k x j = decompComponent mulU s hs k j.val x := rfl

private lemma sum_range_add_mulUPow_divUPow (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id)
    (k : ℕ) (x : E k) (m : ℕ) (hm : m ≤ k / 2) :
    (∑ j ∈ Finset.range m, mulUPow mulU k j (s (k - 2 * j) (decompComponent mulU s hs k j x))) +
      mulUPow mulU k m (divUPow (divU mulU s hs) k m x) = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : mulUPow mulU k m (s (k - 2 * m) (decompComponent mulU s hs k m x)) +
        mulUPow mulU k (m + 1) (divUPow (divU mulU s hs) k (m + 1) x) =
        mulUPow mulU k m (divUPow (divU mulU s hs) k m x) := by
      simp only [mulUPow_succ, divUPow_succ, decompComponent_apply, LinearMap.comp_apply]
      rw [← map_add, section_fStar_add_mulUStep_divUStep mulU s hs (by omega)]
    rw [hstep, ih (by omega)]

/-- Complete reconstruction identity
$\sum_{j=0}^{\lfloor k/2 \rfloor} L^{(k,j)}(s_{k-2j}(\pi_{k,j}(x))) = x$. -/
theorem sum_range_mulUPow_decompComponent (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [hf : IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id)
    (k : ℕ) (x : E k) :
    ∑ j ∈ Finset.range (k / 2 + 1),
      mulUPow mulU k j (s (k - 2 * j) (decompComponent mulU s hs k j x)) = x := by
  rw [Finset.sum_range_succ]
  have hle1 : ∀ m ≤ 1, ∀ y : E m, s m (fStar m y) = y := by
    rintro (_ | _ | m) hm y
    · exact (LinearMap.ker_eq_bot.mp hf.ker_fStar_zero) (DFunLike.congr_fun (hs 0) (fStar 0 y))
    · exact (LinearMap.ker_eq_bot.mp hf.ker_fStar_one) (DFunLike.congr_fun (hs 1) (fStar 1 y))
    · omega
  have htop : s (k - 2 * (k / 2)) (decompComponent mulU s hs k (k / 2) x) =
      divUPow (divU mulU s hs) k (k / 2) x :=
    hle1 (k - 2 * (k / 2)) (by omega) (divUPow (divU mulU s hs) k (k / 2) x)
  rw [htop]
  exact sum_range_add_mulUPow_divUPow mulU s hs k x (k / 2) le_rfl

/-- Reconstruction linear map
$\Phi_k : \prod_{j=0}^{\lfloor k/2 \rfloor} H^{k-2j} \to_R E^k$. -/
def formalityReconstruct (mulU : ∀ k, E k →ₗ[R] E (k + 2)) (s : ∀ k, H k →ₗ[R] E k) (k : ℕ) :
    (∀ j : Fin (k / 2 + 1), H (k - 2 * j.val)) →ₗ[R] E k :=
  ∑ j : Fin (k / 2 + 1),
    ((mulUPow mulU k j.val).comp (s (k - 2 * j.val))).comp (LinearMap.proj j)

/-- Definitional expansion of `formalityReconstruct`. -/
lemma formalityReconstruct_def (mulU : ∀ k, E k →ₗ[R] E (k + 2)) (s : ∀ k, H k →ₗ[R] E k)
    (k : ℕ) :
    formalityReconstruct mulU s k =
      ∑ j : Fin (k / 2 + 1),
        ((mulUPow mulU k j.val).comp (s (k - 2 * j.val))).comp (LinearMap.proj j) := rfl

/-- Evaluation of `formalityReconstruct` on a tuple of fiber classes $\alpha$. -/
@[simp, grind =]
lemma formalityReconstruct_apply (mulU : ∀ k, E k →ₗ[R] E (k + 2)) (s : ∀ k, H k →ₗ[R] E k)
    (k : ℕ) (α : ∀ j : Fin (k / 2 + 1), H (k - 2 * j.val)) :
    formalityReconstruct mulU s k α =
      ∑ j : Fin (k / 2 + 1), mulUPow mulU k j.val (s (k - 2 * j.val) (α j)) := by
  simp [formalityReconstruct_def]

/-- Canonical $R$-linear equivariant formality decomposition
$(\prod_{j=0}^{\lfloor k/2 \rfloor} H^{k-2j}) \simeq_R E^k$, with forward map
`formalityReconstruct` and inverse `equivariantDecomp`. -/
noncomputable def equivariantFormalityEquiv (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k : ℕ) :
    (∀ j : Fin (k / 2 + 1), H (k - 2 * j.val)) ≃ₗ[R] E k :=
  LinearEquiv.ofLinearMap (formalityReconstruct mulU s k) (equivariantDecomp mulU s hs k)
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, formalityReconstruct_apply,
        equivariantDecomp_apply]
      rw [Fin.sum_univ_eq_sum_range
        (fun j ↦ mulUPow mulU k j (s (k - 2 * j) (decompComponent mulU s hs k j x)))]
      exact sum_range_mulUPow_decompComponent mulU s hs k x)
    (LinearMap.ext fun α ↦ funext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, formalityReconstruct_apply,
        equivariantDecomp_apply, map_sum]
      rw [Finset.sum_eq_single i]
      · exact decompComponent_mulUPow_self mulU s hs k i.val (Nat.le_of_lt_succ i.isLt) (α i)
      · exact fun b _ hbi ↦ decompComponent_mulUPow_ne mulU s hs k i.val b.val
          (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ b.isLt) (Fin.val_ne_of_ne hbi.symm) (α b)
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim)

/-- The underlying forward linear map of `equivariantFormalityEquiv` is `formalityReconstruct`. -/
lemma equivariantFormalityEquiv_def (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id) (k : ℕ) :
    (equivariantFormalityEquiv mulU s hs k).toLinearMap = formalityReconstruct mulU s k := rfl

/-- Evaluation of `equivariantFormalityEquiv` on a tuple of fiber classes $\alpha$. -/
@[simp, grind =]
lemma equivariantFormalityEquiv_apply (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id)
    (k : ℕ) (α : ∀ j : Fin (k / 2 + 1), H (k - 2 * j.val)) :
    equivariantFormalityEquiv mulU s hs k α =
      ∑ j : Fin (k / 2 + 1), mulUPow mulU k j.val (s (k - 2 * j.val) (α j)) :=
  formalityReconstruct_apply mulU s k α

/-- Inverse evaluation of `equivariantFormalityEquiv` agrees with `equivariantDecomp`. -/
@[simp, grind =]
lemma equivariantFormalityEquiv_symm_apply (mulU : ∀ k, E k →ₗ[R] E (k + 2))
    {fStar : ∀ k, E k →ₗ[R] H k} [IsEquivariantlyFormal mulU fStar]
    (s : ∀ k, H k →ₗ[R] E k) (hs : ∀ k, (fStar k).comp (s k) = LinearMap.id)
    (k : ℕ) (x : E k) :
    (equivariantFormalityEquiv mulU s hs k).symm x = equivariantDecomp mulU s hs k x := rfl

end EquivariantFormality

section CoordinateShiftAndWitnesses

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Coordinate-shift Euler multiplication operator on
$k \mapsto (\mathrm{Fin}(\lfloor k / 2 \rfloor + 1) \to M)$. -/
def coordShiftMulU (k : ℕ) :
    (Fin (k / 2 + 1) → M) →ₗ[R] (Fin ((k + 2) / 2 + 1) → M) where
  toFun x j := if j.val = 0 then 0 else x ⟨j.val - 1, by omega⟩
  map_add' x y := by ext ⟨_ | j, hj⟩ <;> simp
  map_smul' r x := by ext ⟨_ | j, hj⟩ <;> simp

/-- Definitional coordinate expansion of `coordShiftMulU`. -/
lemma coordShiftMulU_def (k : ℕ) (x : Fin (k / 2 + 1) → M) (j : Fin ((k + 2) / 2 + 1)) :
    coordShiftMulU (R := R) (M := M) k x j =
      if j.val = 0 then 0 else x ⟨j.val - 1, by omega⟩ := rfl

/-- Coordinate $0$ of `coordShiftMulU k x` vanishes. -/
@[simp, grind =]
lemma coordShiftMulU_apply_zero (k : ℕ) (x : Fin (k / 2 + 1) → M) :
    coordShiftMulU (R := R) (M := M) k x 0 = 0 := rfl

/-- Successor coordinate `j + 1` of `coordShiftMulU k x` equals `x j`. -/
@[simp, grind =]
lemma coordShiftMulU_apply_succ (k : ℕ) (x : Fin (k / 2 + 1) → M) (j : ℕ)
    (hj : j + 1 < (k + 2) / 2 + 1) :
    coordShiftMulU (R := R) (M := M) k x ⟨j + 1, hj⟩ = x ⟨j, by omega⟩ := rfl

/-- Fiber restriction extracting coordinate $0$ on $\mathrm{Fin}(\lfloor k / 2 \rfloor + 1) \to
M$. -/
def coordShiftFStar (k : ℕ) : (Fin (k / 2 + 1) → M) →ₗ[R] M :=
  LinearMap.proj (R := R) (φ := fun _ : Fin (k / 2 + 1) ↦ M) 0

/-- Definitional expansion of `coordShiftFStar`. -/
lemma coordShiftFStar_def (k : ℕ) :
    coordShiftFStar (R := R) (M := M) k =
      LinearMap.proj (R := R) (φ := fun _ : Fin (k / 2 + 1) ↦ M) 0 := rfl

/-- Evaluation of `coordShiftFStar k` extracts the $0$-th coordinate. -/
@[simp, grind =]
lemma coordShiftFStar_apply (k : ℕ) (x : Fin (k / 2 + 1) → M) :
    coordShiftFStar (R := R) (M := M) k x = x 0 := rfl

/-- Canonical $0$-th coordinate $R$-linear section $M \to_R (\mathrm{Fin}(\lfloor k / 2 \rfloor +
1) \to M)$. -/
def coordShiftSection (k : ℕ) : M →ₗ[R] (Fin (k / 2 + 1) → M) where
  toFun m i := if i.val = 0 then m else 0
  map_add' x y := by ext ⟨_ | i, hi⟩ <;> simp
  map_smul' r x := by ext ⟨_ | i, hi⟩ <;> simp

/-- Definitional coordinate expansion of `coordShiftSection`. -/
lemma coordShiftSection_def (k : ℕ) (m : M) (i : Fin (k / 2 + 1)) :
    coordShiftSection (R := R) (M := M) k m i = if i.val = 0 then m else 0 := rfl

/-- Coordinate $0$ of `coordShiftSection k m` equals $m$. -/
@[simp, grind =]
lemma coordShiftSection_apply_zero (k : ℕ) (m : M) :
    coordShiftSection (R := R) (M := M) k m 0 = m := rfl

/-- `coordShiftSection k` is a right inverse to `coordShiftFStar k`. -/
@[simp, grind =]
lemma coordShiftFStar_comp_section (k : ℕ) :
    (coordShiftFStar (R := R) (M := M) k).comp (coordShiftSection k) = LinearMap.id := by
  ext m; simp

/-- The coordinate-shift graded module over any $R$-module $M$ is equivariantly formal. -/
theorem isEquivariantlyFormal_coordShift :
    IsEquivariantlyFormal (coordShiftMulU (R := R) (M := M))
      (coordShiftFStar (R := R) (M := M)) := by
  refine IsEquivariantlyFormal.of_section (coordShiftSection (R := R) (M := M))
    coordShiftFStar_comp_section
    (fun k x y hxy ↦ funext fun i ↦ ?_)
    (fun k ↦ le_antisymm (fun x hx ↦ ?_) (fun x ⟨y, hy⟩ ↦ ?_))
    (LinearMap.ker_eq_bot.mpr fun x y hxy ↦ funext fun i ↦ by fin_cases i; exact hxy)
    (LinearMap.ker_eq_bot.mpr fun x y hxy ↦ funext fun i ↦ by fin_cases i; exact hxy)
  · have h := congrFun hxy ⟨i.val + 1, by omega⟩
    simpa [coordShiftMulU_def] using h
  · refine ⟨fun i ↦ x ⟨i.val + 1, by omega⟩, funext fun j ↦ ?_⟩
    rcases j with ⟨_ | j, hj⟩
    · simpa [coordShiftMulU_def, coordShiftFStar_apply] using hx.symm
    · simp [coordShiftMulU_def]
  · rw [LinearMap.mem_ker, ← hy]; simp

/-- Equivariant formality instance for the coordinate-shift graded module over $M$. -/
instance instIsEquivariantlyFormalCoordShift :
    IsEquivariantlyFormal (coordShiftMulU (R := R) (M := M))
      (coordShiftFStar (R := R) (M := M)) := isEquivariantlyFormal_coordShift

/-- Instantiation of `equivariantFormalityEquiv` on the coordinate-shift graded module. -/
noncomputable def coordShiftFormalityEquiv (k : ℕ) :
    (Fin (k / 2 + 1) → M) ≃ₗ[R] (Fin (k / 2 + 1) → M) :=
  equivariantFormalityEquiv (coordShiftMulU (R := R) (M := M))
    (coordShiftSection (R := R) (M := M)) coordShiftFStar_comp_section k

/-- Positive non-vacuity witness on any nontrivial $R$-module $M$: the coordinate-shift system is
equivariantly formal with nonzero `coordShiftMulU 0`. -/
theorem exists_isEquivariantlyFormal_coordShift [Nontrivial M] :
    ∃ (L : ∀ k, (Fin (k / 2 + 1) → M) →ₗ[R] (Fin ((k + 2) / 2 + 1) → M))
      (f : ∀ k, (Fin (k / 2 + 1) → M) →ₗ[R] M),
      L 0 ≠ 0 ∧ IsEquivariantlyFormal L f := by
  refine ⟨coordShiftMulU, coordShiftFStar, fun h0 ↦ ?_, isEquivariantlyFormal_coordShift⟩
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have heval : coordShiftMulU (R := R) (M := M) 0 (fun _ ↦ m) ⟨0 + 1, by omega⟩ = 0 := by
    rw [h0]; rfl
  rw [coordShiftMulU_apply_succ] at heval
  exact hm heval

/-- Negative witness: identically zero Euler multiplication on any nontrivial $R$-module $M$ fails
`IsEquivariantlyFormal`. -/
theorem not_isEquivariantlyFormal_zero_mulU [Nontrivial M] :
    ¬ IsEquivariantlyFormal (R := R) (E := fun _ ↦ M) (H := fun _ ↦ M)
      (fun _ ↦ 0) (fun _ ↦ LinearMap.id) := by
  intro h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (h.mulU_injective 0 (rfl : (0 : M →ₗ[R] M) m = (0 : M →ₗ[R] M) 0))

/-- Negative witness: identically zero fiber restriction onto any nontrivial $R$-module $M$ fails
`IsEquivariantlyFormal`. -/
theorem not_isEquivariantlyFormal_zero_fStar [Nontrivial M] :
    ¬ IsEquivariantlyFormal (R := R) (E := fun _ ↦ M) (H := fun _ ↦ M)
      (fun _ ↦ LinearMap.id) (fun _ ↦ 0) := by
  intro h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨x, hx⟩ := h.fStar_surjective 0 m
  exact hm hx.symm

/-- Non-tautology witness on any nontrivial $R$-module $M$. -/
theorem exists_not_isEquivariantlyFormal [Nontrivial M] :
    ∃ (L : ℕ → M →ₗ[R] M) (f : ℕ → M →ₗ[R] M), ¬ IsEquivariantlyFormal L f :=
  ⟨fun _ ↦ 0, fun _ ↦ LinearMap.id, not_isEquivariantlyFormal_zero_mulU⟩

end CoordinateShiftAndWitnesses

section ClassifyingPointFormality

variable {R : Type*} [CommRing R]

variable (R) in
/-- Ordinary cohomology submodule $H^k(\mathrm{pt}; R) \le R$ of a point ($\top$ in degree $0$ and
$\bot$ in positive degrees). -/
def bs1PointSubmodule (k : ℕ) : Submodule R R := if k = 0 then ⊤ else ⊥

/-- Definitional expansion of `bs1PointSubmodule`. -/
lemma bs1PointSubmodule_def (k : ℕ) : bs1PointSubmodule R k = if k = 0 then ⊤ else ⊥ := rfl

/-- Degree-$0$ value of `bs1PointSubmodule R` is `⊤`. -/
@[simp, grind =]
lemma bs1PointSubmodule_zero : bs1PointSubmodule R 0 = ⊤ := rfl

/-- Positive-degree vanishing of `bs1PointSubmodule R`. -/
@[simp, grind =]
lemma bs1PointSubmodule_ne_zero {k : ℕ} (hk : k ≠ 0) : bs1PointSubmodule R k = ⊥ := by
  simp [bs1PointSubmodule_def, hk]

/-- Euler multiplication by $X$ mapping $H^k(BS^1; R)$ into $H^{k+2}(BS^1; R)$. -/
noncomputable def bs1MulU (k : ℕ) :
    bs1DegreeSubmodule (R := R) k →ₗ[R] bs1DegreeSubmodule (R := R) (k + 2) where
  toFun p :=
    ⟨(p : Polynomial R) * X, by
      rcases p with ⟨f, hp⟩
      rw [bs1DegreeSubmodule_def] at hp ⊢
      by_cases hk : k % 2 = 0
      · have hk2 : (k + 2) % 2 = 0 := by omega
        have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
        simp only [hk, hk2, ↓reduceIte, LinearMap.mem_range] at hp ⊢
        obtain ⟨r, hr⟩ := hp
        exact ⟨r, by rw [hdiv, ← hr, Polynomial.monomial_mul_X]⟩
      · have hk2 : (k + 2) % 2 ≠ 0 := by omega
        simp only [hk, hk2, ↓reduceIte, Submodule.mem_bot] at hp ⊢
        rw [hp, zero_mul]⟩
  map_add' p q := Subtype.ext (add_mul (p : Polynomial R) (q : Polynomial R) X)
  map_smul' r p := Subtype.ext (Algebra.smul_mul_assoc r (p : Polynomial R) X)

/-- Coercion of `bs1MulU k p` to `Polynomial R` is multiplication by $X$. -/
@[simp, grind =]
lemma coe_bs1MulU (k : ℕ) (p : bs1DegreeSubmodule (R := R) k) :
    ((bs1MulU (R := R) k p : bs1DegreeSubmodule (R := R) (k + 2)) : Polynomial R) =
      (p : Polynomial R) * X := rfl

/-- Fiber restriction $f^*_k : H^k(BS^1; R) \to_R H^k(\mathrm{pt}; R)$ extracting `bs1CoeffDeg 0`
in degree $0$ and vanishing in positive degrees. -/
noncomputable def bs1PointFStar (k : ℕ) :
    bs1DegreeSubmodule (R := R) k →ₗ[R] bs1PointSubmodule R k :=
  if hk : k = 0 then
    ((bs1CoeffDeg (R := R) k).comp (bs1DegreeSubmodule (R := R) k).subtype).codRestrict
      (bs1PointSubmodule R k) fun _ ↦ by simp [bs1PointSubmodule_def, hk]
  else 0

/-- Canonical $R$-linear section $s_k : H^k(\mathrm{pt}; R) \to_R H^k(BS^1; R)$ embedding constants
in degree $0$ via `monomial 0` and vanishing in positive degrees. -/
noncomputable def bs1PointSection (k : ℕ) :
    bs1PointSubmodule R k →ₗ[R] bs1DegreeSubmodule (R := R) k :=
  if hk : k = 0 then
    ((monomial 0).comp (bs1PointSubmodule R k).subtype).codRestrict
      (bs1DegreeSubmodule (R := R) k) fun r ↦ by
        subst hk; rw [bs1DegreeSubmodule_even 0 rfl]; exact ⟨r.val, rfl⟩
  else 0

/-- `bs1PointSection k` is a right inverse to `bs1PointFStar k`. -/
@[simp, grind =]
theorem bs1PointFStar_comp_section (k : ℕ) :
    (bs1PointFStar (R := R) k).comp (bs1PointSection (R := R) k) = LinearMap.id := by
  ext ⟨v, hv⟩
  by_cases hk : k = 0
  · subst hk
    exact Polynomial.coeff_monomial_same 0 v
  · rw [bs1PointSubmodule_ne_zero hk, Submodule.mem_bot] at hv
    simp [bs1PointFStar, hk, hv]

/-- Over every commutative ring $R$, the classifying-space point fibration on $H^*(BS^1; R)$ is
equivariantly formal. -/
theorem isEquivariantlyFormal_bs1Point :
    IsEquivariantlyFormal (bs1MulU (R := R)) (bs1PointFStar (R := R)) := by
  refine IsEquivariantlyFormal.of_section (bs1PointSection (R := R)) bs1PointFStar_comp_section
    (fun k x y hxy ↦ ?_)
    (fun k ↦ le_antisymm (fun z _ ↦ ?_) (fun _ _ ↦ by simp [bs1PointFStar])) ?_ ?_
  · apply Subtype.ext
    have hmul : (x : Polynomial R) * X = (y : Polynomial R) * X := congrArg Subtype.val hxy
    ext n
    simpa [Polynomial.coeff_mul_X] using congrArg (fun f : Polynomial R ↦ f.coeff (n + 1)) hmul
  · rcases z with ⟨y, hy⟩
    rw [bs1DegreeSubmodule_def] at hy
    by_cases hk : k % 2 = 0
    · have hk2 : (k + 2) % 2 = 0 := by omega
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      simp only [hk2, ↓reduceIte, LinearMap.mem_range] at hy
      obtain ⟨r, hr⟩ := hy
      refine ⟨⟨monomial (k / 2) r, by rw [bs1DegreeSubmodule_even k hk]; exact ⟨r, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      rw [coe_bs1MulU, Polynomial.monomial_mul_X, ← hdiv, hr]
    · have hk2 : (k + 2) % 2 ≠ 0 := by omega
      simp only [hk2, ↓reduceIte, Submodule.mem_bot] at hy
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact Subtype.ext hy.symm
  · rw [LinearMap.ker_eq_bot']
    rintro ⟨x, hx0⟩ hx
    have hx_mem : x ∈ bs1DegreeSubmodule (R := R) 0 := hx0
    rw [bs1DegreeSubmodule_even 0 rfl, LinearMap.mem_range] at hx_mem
    obtain ⟨r, hr⟩ := hx_mem
    have h0 : x.coeff 0 = 0 := congrArg Subtype.val hx
    rw [← hr, Polynomial.coeff_monomial_same] at h0
    have hx_zero : x = 0 := by rw [← hr, h0, map_zero]
    exact Subtype.ext hx_zero
  · rw [LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ _
    rw [bs1DegreeSubmodule_odd 1 (by decide), Submodule.mem_bot] at hx
    exact Subtype.ext hx

/-- Equivariant formality instance for the classifying-space point fibration on $H^*(BS^1; R)$. -/
instance instIsEquivariantlyFormalBS1Point :
    IsEquivariantlyFormal (bs1MulU (R := R)) (bs1PointFStar (R := R)) :=
  isEquivariantlyFormal_bs1Point

/-- Instantiation of `equivariantFormalityEquiv` on the classifying-space point fibration
$\prod_{j=0}^{\lfloor k/2 \rfloor} H^{k-2j}(\mathrm{pt}; R) \simeq_R H^k(BS^1; R)$. -/
noncomputable def bs1PointFormalityEquiv (k : ℕ) :
    (∀ j : Fin (k / 2 + 1), bs1PointSubmodule R (k - 2 * j.val)) ≃ₗ[R]
      bs1DegreeSubmodule (R := R) k :=
  equivariantFormalityEquiv (bs1MulU (R := R))
    (bs1PointSection (R := R)) bs1PointFStar_comp_section k

end ClassifyingPointFormality

end AlgebraicTopology
