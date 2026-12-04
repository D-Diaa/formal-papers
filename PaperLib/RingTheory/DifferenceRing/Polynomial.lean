module

public import PaperLib.RingTheory.DifferenceRing.Ideal

/-!
# Difference Polynomial Rings, Universal Evaluation, and Bilateral Jet Hulls

This module formalizes free commutative difference polynomial algebras over canonical ring
endomorphisms `σ : R →+* R` on multivariable jet indeterminates `ι × ℕ`, together with universal
difference evaluation, vanishing difference ideals, and the bilateral integer-jet inversive hull:

- **Difference polynomial rings and jet shifts (`MvPolynomial.diffX`,
  `MvPolynomial.differenceEndo`)**: over any commutative semiring `R` with endomorphism
  `σ : R →+* R` and index type `ι`, `MvPolynomial (ι × ℕ) R` carries the canonical difference
  endomorphism sending `C r ↦ C (σ r)` and `X (i, n) ↦ X (i, n + 1)`, with primary difference
  indeterminates `diffX R i = X (i, 0)`.
- **Difference evaluation (`MvPolynomial.differenceEval₂Hom`, `MvPolynomial.differenceAeval`)** and
  **bilateral jet automorphisms (`MvPolynomial.differenceEquiv`, `MvPolynomial.toBilateralJet`)**:
  evaluating `X (i, n)` at `(τ^[n]) (x i)` defines canonical ring and `R`-algebra homomorphisms,
  while adjoining integer-indexed jets `ι × ℤ` over a semiring automorphism `τ : R ≃+* R` equips
  `MvPolynomial (ι × ℤ) R` with a bilateral shift automorphism extending `differenceEndo`.
- **Iterated shifts, total degree stability, and non-inversiveness**: `(differenceEndo ι σ)^[k]`
  maps `X (i, n)` to `X (i, n + k)`, preserves multi-index weights so
  `(differenceEndo ι σ P).totalDegree ≤ P.totalDegree` with equality when `σ` is injective, is
  injective if and only if `σ` is injective, and fails to be surjective (hence is not inversive)
  whenever `R` is nontrivial and `ι` is nonempty.
- **Universal property and vanishing difference ideals
  (`MvPolynomial.existsUnique_difference_ringHom`, `MvPolynomial.existsUnique_difference_algHom`,
  `MvPolynomial.vanishingDifferenceIdeal`)**: `differenceEval₂Hom` is the unique difference
  homomorphism extending `f : R →+* S` along `diffX`, and its kernel is a difference ideal,
  reflexive when `τ` is injective, and prime and perfect over an integral domain `S` with injective
  `τ`.
- **Bilateral jet inversive hull (`MvPolynomial.differenceInversiveHullEquiv`)**: for any
  commutative ring `R` and automorphism `τ : R ≃+* R`, universal lifting of `toBilateralJet R ι`
  establishes a canonical difference-ring isomorphism from
  `(MvPolynomial.differenceEndo ι (τ : R →+* R)).InversiveHull` onto `MvPolynomial (ι × ℤ) R`,
  complemented by concrete nontrivial witnesses over `ℚ`.

## Main declarations

- `MvPolynomial.diffX`, `MvPolynomial.differenceEndo`: primary difference indeterminates `X (i, 0)`
  and the canonical jet-shifting difference endomorphism on `MvPolynomial (ι × ℕ) R`.
- `MvPolynomial.differenceEval₂Hom`, `MvPolynomial.differenceAeval`: universal difference ring and
  `R`-algebra evaluation morphisms into `(S, τ)`.
- `MvPolynomial.differenceEquiv`, `MvPolynomial.toBilateralJet`: bilateral jet automorphism on
  `MvPolynomial (ι × ℤ) R` and injective embedding from `MvPolynomial (ι × ℕ) R`.
- `MvPolynomial.totalDegree_differenceEndo_le`,
  `MvPolynomial.totalDegree_differenceEndo_of_injective`,
  `MvPolynomial.injective_differenceEndo_iff`, `MvPolynomial.not_surjective_differenceEndo`,
  `MvPolynomial.not_isInversive_differenceEndo`: degree stability, injectivity equivalence, and
  non-inversiveness.
- `MvPolynomial.differenceEval₂Hom_comp_differenceEndo`,
  `MvPolynomial.existsUnique_difference_ringHom`, `MvPolynomial.existsUnique_difference_algHom`:
  intertwining and universal properties of difference polynomial rings.
- `MvPolynomial.vanishingDifferenceIdeal`,
  `MvPolynomial.isDifference_vanishingDifferenceIdeal`,
  `MvPolynomial.isReflexiveDifference_vanishingDifferenceIdeal`,
  `MvPolynomial.isPrime_vanishingDifferenceIdeal`,
  `MvPolynomial.isPerfectDifference_vanishingDifferenceIdeal`: vanishing difference ideals and
  their position in the reflexive/prime/perfect hierarchy.
- `MvPolynomial.differenceInversiveHullEquiv`,
  `MvPolynomial.differenceInversiveHullEquiv_inversiveHullAut`: canonical isomorphism identifying
  the inversive hull of `MvPolynomial (ι × ℕ) R` with `MvPolynomial (ι × ℤ) R`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### Jet indeterminates, difference evaluation, and bilateral jet polynomial rings -/

section ExplicitRingDefs

variable (R : Type*) [CommSemiring R]

/-- The $i$-th primary difference indeterminate $X_i := X_{i, 0}$ in the difference polynomial
semiring `MvPolynomial (ι × ℕ) R`. -/
noncomputable def diffX {ι : Type*} (i : ι) : MvPolynomial (ι × ℕ) R :=
  MvPolynomial.X (i, 0)

/-- Definitional equality for `MvPolynomial.diffX`. -/
theorem diffX_def {ι : Type*} (i : ι) : diffX R i = MvPolynomial.X (i, 0) :=
  rfl

/-- The natural inclusion $\eta : R[X_{i, n} \mid (i, n) \in \iota \times \mathbb{N}] \to
R[X_{i, z} \mid (i, z) \in \iota \times \mathbb{Z}]$ embedding $\mathbb{N}$-indexed jets into
bilateral $\mathbb{Z}$-indexed jets via $(i, n) \mapsto (i, (n : \mathbb{Z}))$. -/
noncomputable def toBilateralJet (ι : Type*) :
    MvPolynomial (ι × ℕ) R →+* MvPolynomial (ι × ℤ) R :=
  (MvPolynomial.rename (Prod.map id Int.ofNat)).toRingHom

/-- Definitional equality for `MvPolynomial.toBilateralJet`. -/
theorem toBilateralJet_def (ι : Type*) :
    toBilateralJet R ι = (MvPolynomial.rename (Prod.map id Int.ofNat)).toRingHom :=
  rfl

/-- `MvPolynomial.toBilateralJet` acts as the identity on constants $C(r)$. -/
@[simp, grind =]
theorem toBilateralJet_C (ι : Type*) (r : R) : toBilateralJet R ι (C r) = C r := by
  simp [toBilateralJet_def]

/-- `MvPolynomial.toBilateralJet` maps $X_{i, n}$ to the bilateral jet $X_{i, (n : \mathbb{Z})}$. -/
@[simp, grind =]
theorem toBilateralJet_X (ι : Type*) (i : ι) (n : ℕ) :
    toBilateralJet R ι (X (i, n)) = X (i, (n : ℤ)) := by
  simp [toBilateralJet_def]

/-- `MvPolynomial.toBilateralJet` maps `diffX R i` to the order-$0$ bilateral jet $X_{i, 0}$. -/
@[simp]
theorem toBilateralJet_diffX (ι : Type*) (i : ι) :
    toBilateralJet R ι (diffX R i) = X (i, 0) := by
  rw [diffX_def, toBilateralJet_X, Nat.cast_zero]

private lemma injective_prodMap_ofNat {ι : Type*} :
    Function.Injective (Prod.map (id : ι → ι) Int.ofNat) :=
  Function.Injective.prodMap Function.injective_id fun _ _ h ↦ Int.ofNat.inj h

/-- The natural inclusion `MvPolynomial.toBilateralJet R ι` into the bilateral jet polynomial
semiring is injective. -/
theorem injective_toBilateralJet (ι : Type*) : Function.Injective (toBilateralJet R ι) :=
  MvPolynomial.rename_injective _ injective_prodMap_ofNat

end ExplicitRingDefs

section Definitions

variable {R S ι : Type*} [CommSemiring R] [CommSemiring S]

/-- The canonical difference endomorphism $\sigma_\iota$ on `MvPolynomial (ι × ℕ) R` associated to
a semiring endomorphism $\sigma : R \to R$, mapping $C(r) \mapsto C(\sigma(r))$ and shifting jet
indices $X_{i, n} \mapsto X_{i, n + 1}$. -/
noncomputable def differenceEndo (ι : Type*) (σ : R →+* R) :
    MvPolynomial (ι × ℕ) R →+* MvPolynomial (ι × ℕ) R :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ) fun p ↦ MvPolynomial.X (p.1, p.2 + 1)

/-- Definitional equality for `MvPolynomial.differenceEndo`. -/
theorem differenceEndo_def (ι : Type*) (σ : R →+* R) :
    differenceEndo ι σ =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ) fun p ↦ MvPolynomial.X (p.1, p.2 + 1) :=
  rfl

/-- `MvPolynomial.differenceEndo` acts on constants via $C(r) \mapsto C(\sigma(r))$. -/
@[simp, grind =]
theorem differenceEndo_C (ι : Type*) (σ : R →+* R) (r : R) :
    differenceEndo ι σ (C r) = C (σ r) := by
  simp [differenceEndo_def]

/-- `MvPolynomial.differenceEndo` shifts jet indeterminates $X_{i, n} \mapsto X_{i, n + 1}$. -/
@[simp, grind =]
theorem differenceEndo_X (ι : Type*) (σ : R →+* R) (i : ι) (n : ℕ) :
    differenceEndo ι σ (X (i, n)) = X (i, n + 1) := by
  simp [differenceEndo_def]

/-- `MvPolynomial.differenceEndo` maps the primary difference indeterminate `diffX R i` to the
first-order jet indeterminate $X_{i, 1}$. -/
theorem differenceEndo_diffX (ι : Type*) (σ : R →+* R) (i : ι) :
    differenceEndo ι σ (diffX R i) = X (i, 1) :=
  differenceEndo_X ι σ i 0

/-- Factorization of `MvPolynomial.differenceEndo` as coefficient mapping `MvPolynomial.map σ`
followed by variable renaming along `Prod.map id Nat.succ`. -/
theorem differenceEndo_eq_rename_comp_map (ι : Type*) (σ : R →+* R) :
    differenceEndo ι σ =
      (MvPolynomial.rename (Prod.map id Nat.succ)).toRingHom.comp (MvPolynomial.map σ) :=
  MvPolynomial.ringHom_ext (fun r ↦ by simp) fun ⟨i, n⟩ ↦ by simp

/-- Action of `MvPolynomial.differenceEndo` on a single monomial `monomial d r`, shifting the
multi-index `d` along `Prod.map id Nat.succ` and applying $\sigma$ to the coefficient $r$. -/
theorem differenceEndo_monomial (ι : Type*) (σ : R →+* R) (d : (ι × ℕ) →₀ ℕ) (r : R) :
    differenceEndo ι σ (monomial d r) = monomial (d.mapDomain (Prod.map id Nat.succ)) (σ r) := by
  rw [differenceEndo_eq_rename_comp_map, RingHom.comp_apply, map_monomial, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, rename_monomial]

/-- Difference evaluation $\mathrm{ev}^{\mathrm{diff}}_{f, x} : R\{X_i\}_{i \in \iota} \to S$ along
a target endomorphism $\tau : S \to S$, a base homomorphism $f : R \to S$, and a tuple
$x : \iota \to S$, sending $C(r) \mapsto f(r)$ and $X_{i, n} \mapsto \tau^n(x_i)$. -/
noncomputable def differenceEval₂Hom (τ : S →+* S) (f : R →+* S) (x : ι → S) :
    MvPolynomial (ι × ℕ) R →+* S :=
  MvPolynomial.eval₂Hom f fun p ↦ (τ^[p.2]) (x p.1)

/-- Definitional equality for `MvPolynomial.differenceEval₂Hom`. -/
theorem differenceEval₂Hom_def (τ : S →+* S) (f : R →+* S) (x : ι → S) :
    differenceEval₂Hom τ f x = MvPolynomial.eval₂Hom f fun p ↦ (τ^[p.2]) (x p.1) :=
  rfl

/-- `MvPolynomial.differenceEval₂Hom` maps constants $C(r)$ to $f(r)$. -/
@[simp, grind =]
theorem differenceEval₂Hom_C (τ : S →+* S) (f : R →+* S) (x : ι → S) (r : R) :
    differenceEval₂Hom τ f x (C r) = f r := by
  simp [differenceEval₂Hom_def]

/-- `MvPolynomial.differenceEval₂Hom` evaluates the jet indeterminate $X_{i, n}$ at
$\tau^n(x_i)$. -/
@[simp, grind =]
theorem differenceEval₂Hom_X (τ : S →+* S) (f : R →+* S) (x : ι → S) (i : ι) (n : ℕ) :
    differenceEval₂Hom τ f x (X (i, n)) = (τ^[n]) (x i) := by
  simp [differenceEval₂Hom_def]

/-- Evaluating `MvPolynomial.differenceEval₂Hom` at the primary difference indeterminate `diffX R i`
recovers $x_i$. -/
@[simp]
theorem differenceEval₂Hom_diffX (τ : S →+* S) (f : R →+* S) (x : ι → S) (i : ι) :
    differenceEval₂Hom τ f x (diffX R i) = x i := by
  rw [diffX_def, differenceEval₂Hom_X, Function.iterate_zero_apply]

/-- $R$-algebra difference evaluation $\mathrm{ev}^{\mathrm{diff}}_x : R\{X_i\}_{i \in \iota}
\to_R S$ into an $R$-algebra $S$ equipped with a semiring endomorphism $\tau : S \to S$, sending
$X_{i, n} \mapsto \tau^n(x_i)$. -/
noncomputable def differenceAeval [Algebra R S] (τ : S →+* S) (x : ι → S) :
    MvPolynomial (ι × ℕ) R →ₐ[R] S :=
  MvPolynomial.aeval fun p ↦ (τ^[p.2]) (x p.1)

/-- Definitional equality for `MvPolynomial.differenceAeval`. -/
theorem differenceAeval_def [Algebra R S] (τ : S →+* S) (x : ι → S) :
    differenceAeval (R := R) τ x = MvPolynomial.aeval fun p ↦ (τ^[p.2]) (x p.1) :=
  rfl

/-- `MvPolynomial.differenceAeval` evaluates the jet indeterminate $X_{i, n}$ at $\tau^n(x_i)$. -/
@[simp, grind =]
theorem differenceAeval_X [Algebra R S] (τ : S →+* S) (x : ι → S) (i : ι) (n : ℕ) :
    differenceAeval (R := R) τ x (X (i, n)) = (τ^[n]) (x i) := by
  simp [differenceAeval_def]

/-- Evaluating `MvPolynomial.differenceAeval` at the primary difference indeterminate `diffX R i`
recovers $x_i$. -/
@[simp]
theorem differenceAeval_diffX [Algebra R S] (τ : S →+* S) (x : ι → S) (i : ι) :
    differenceAeval (R := R) τ x (diffX R i) = x i := by
  rw [diffX_def, differenceAeval_X, Function.iterate_zero_apply]

/-- `MvPolynomial.differenceAeval` maps constants $C(r)$ via `algebraMap R S`. -/
theorem differenceAeval_C [Algebra R S] (τ : S →+* S) (x : ι → S) (r : R) :
    differenceAeval (R := R) τ x (C r) = algebraMap R S r := by
  rw [differenceAeval_def, aeval_C]

/-- Function-level bridge between `MvPolynomial.differenceAeval` and
`MvPolynomial.differenceEval₂Hom (algebraMap R S)`. -/
theorem coe_differenceAeval [Algebra R S] (τ : S →+* S) (x : ι → S) :
    ⇑(differenceAeval (R := R) τ x) = ⇑(differenceEval₂Hom τ (algebraMap R S) x) :=
  rfl

/-- Underlying `RingHom` of `MvPolynomial.differenceAeval` equals
`MvPolynomial.differenceEval₂Hom τ (algebraMap R S) x`. -/
theorem differenceAeval_toRingHom [Algebra R S] (τ : S →+* S) (x : ι → S) :
    (differenceAeval (R := R) τ x).toRingHom = differenceEval₂Hom τ (algebraMap R S) x :=
  rfl

/-- The bilateral difference automorphism $\widetilde{\tau}_\iota$ on the integer-jet polynomial
semiring `MvPolynomial (ι × ℤ) R` associated to a semiring automorphism $\tau : R \simeq_{+\cdot}
R$, sending $C(r) \mapsto C(\tau(r))$ and $X_{i, z} \mapsto X_{i, z + 1}$ with inverse sending
$C(r) \mapsto C(\tau^{-1}(r))$ and $X_{i, z} \mapsto X_{i, z - 1}$. -/
noncomputable def differenceEquiv (ι : Type*) (τ : R ≃+* R) :
    MvPolynomial (ι × ℤ) R ≃+* MvPolynomial (ι × ℤ) R where
  toFun := MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.toRingHom) fun p ↦
    MvPolynomial.X (p.1, p.2 + 1)
  invFun := MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.symm.toRingHom) fun p ↦
    MvPolynomial.X (p.1, p.2 - 1)
  left_inv P := by
    have h : (MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.symm.toRingHom)
        (fun p : ι × ℤ ↦ MvPolynomial.X (p.1, p.2 - 1))).comp
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.toRingHom)
          (fun p : ι × ℤ ↦ MvPolynomial.X (p.1, p.2 + 1))) = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp) fun ⟨i, z⟩ ↦ by simp
    exact RingHom.congr_fun h P
  right_inv P := by
    have h : (MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.toRingHom)
        (fun p : ι × ℤ ↦ MvPolynomial.X (p.1, p.2 + 1))).comp
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.symm.toRingHom)
          (fun p : ι × ℤ ↦ MvPolynomial.X (p.1, p.2 - 1))) = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp) fun ⟨i, z⟩ ↦ by simp
    exact RingHom.congr_fun h P
  map_mul' := map_mul _
  map_add' := map_add _

/-- Forward `RingHom` characterization of `MvPolynomial.differenceEquiv`. -/
theorem differenceEquiv_def (ι : Type*) (τ : R ≃+* R) :
    (differenceEquiv ι τ).toRingHom =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.toRingHom) fun p ↦
        MvPolynomial.X (p.1, p.2 + 1) :=
  rfl

/-- Inverse `RingHom` characterization of `MvPolynomial.differenceEquiv`. -/
theorem differenceEquiv_symm_def (ι : Type*) (τ : R ≃+* R) :
    (differenceEquiv ι τ).symm.toRingHom =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.symm.toRingHom) fun p ↦
        MvPolynomial.X (p.1, p.2 - 1) :=
  rfl

/-- `MvPolynomial.differenceEquiv` maps constants $C(r)$ to $C(\tau(r))$. -/
@[simp, grind =]
theorem differenceEquiv_C (ι : Type*) (τ : R ≃+* R) (r : R) :
    differenceEquiv ι τ (C r) = C (τ r) := by
  change MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.toRingHom)
    (fun p : ι × ℤ ↦ MvPolynomial.X (p.1, p.2 + 1)) (C r) = C (τ r)
  simp

/-- `MvPolynomial.differenceEquiv` shifts bilateral jet indeterminates
$X_{i, z} \mapsto X_{i, z + 1}$. -/
@[simp, grind =]
theorem differenceEquiv_X (ι : Type*) (τ : R ≃+* R) (i : ι) (z : ℤ) :
    differenceEquiv ι τ (X (i, z)) = X (i, z + 1) := by
  change MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.toRingHom)
    (fun p : ι × ℤ ↦ MvPolynomial.X (p.1, p.2 + 1)) (X (i, z)) = X (i, z + 1)
  simp

/-- `(MvPolynomial.differenceEquiv ι τ).symm` maps constants $C(r)$ to $C(\tau^{-1}(r))$. -/
@[simp, grind =]
theorem differenceEquiv_symm_C (ι : Type*) (τ : R ≃+* R) (r : R) :
    (differenceEquiv ι τ).symm (C r) = C (τ.symm r) := by
  change MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.symm.toRingHom)
    (fun p : ι × ℤ ↦ MvPolynomial.X (p.1, p.2 - 1)) (C r) = C (τ.symm r)
  simp

/-- `(MvPolynomial.differenceEquiv ι τ).symm` shifts bilateral jets backward
$X_{i, z} \mapsto X_{i, z - 1}$. -/
@[simp, grind =]
theorem differenceEquiv_symm_X (ι : Type*) (τ : R ≃+* R) (i : ι) (z : ℤ) :
    (differenceEquiv ι τ).symm (X (i, z)) = X (i, z - 1) := by
  change MvPolynomial.eval₂Hom (MvPolynomial.C.comp τ.symm.toRingHom)
    (fun p : ι × ℤ ↦ MvPolynomial.X (p.1, p.2 - 1)) (X (i, z)) = X (i, z - 1)
  simp

/-- `MvPolynomial.toBilateralJet` intertwines the unilateral difference endomorphism
`differenceEndo ι (τ : R →+* R)` with the bilateral automorphism `differenceEquiv ι τ`. -/
theorem differenceEquiv_comp_toBilateralJet (ι : Type*) (τ : R ≃+* R) :
    (differenceEquiv ι τ).toRingHom.comp (toBilateralJet R ι) =
      (toBilateralJet R ι).comp (differenceEndo ι (τ : R →+* R)) :=
  MvPolynomial.ringHom_ext (fun r ↦ by simp) fun ⟨i, n⟩ ↦ by simp

/-- Pointwise intertwining of `MvPolynomial.toBilateralJet` with `MvPolynomial.differenceEndo` and
`MvPolynomial.differenceEquiv`. -/
@[simp]
theorem differenceEquiv_toBilateralJet (ι : Type*) (τ : R ≃+* R) (P : MvPolynomial (ι × ℕ) R) :
    differenceEquiv ι τ (toBilateralJet R ι P) =
      toBilateralJet R ι (differenceEndo ι (τ : R →+* R) P) :=
  RingHom.congr_fun (differenceEquiv_comp_toBilateralJet ι τ) P

end Definitions

/-! ### Iterated jet shifts, total degree stability, and non-inversiveness -/

section DegreeAndInjectivity

variable {R ι : Type*} [CommSemiring R]

/-- Iterating `MvPolynomial.differenceEndo` $k$ times on a constant $C(r)$ yields
$C(\sigma^k(r))$. -/
@[simp]
theorem differenceEndo_iterate_C (ι : Type*) (σ : R →+* R) (k : ℕ) (r : R) :
    ((differenceEndo ι σ)^[k]) (C r) = C ((σ^[k]) r) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, differenceEndo_C, ih, Function.iterate_succ_apply]

/-- Iterating `MvPolynomial.differenceEndo` $k$ times shifts jet order by $k$:
$\sigma_\iota^k(X_{i, n}) = X_{i, n + k}$. -/
@[simp]
theorem differenceEndo_iterate_X (ι : Type*) (σ : R →+* R) (k : ℕ) (i : ι) (n : ℕ) :
    ((differenceEndo ι σ)^[k]) (X (i, n)) = X (i, n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, differenceEndo_X, ih, Nat.add_right_comm n 1 k, Nat.add_assoc]

/-- Every jet indeterminate $X_{i, n}$ is the $n$-th iterate of `MvPolynomial.differenceEndo` on the
primary indeterminate `diffX R i`: $\sigma_\iota^n(X_i) = X_{i, n}$. -/
@[simp]
theorem differenceEndo_iterate_diffX (ι : Type*) (σ : R →+* R) (n : ℕ) (i : ι) :
    ((differenceEndo ι σ)^[n]) (diffX R i) = X (i, n) := by
  rw [diffX_def, differenceEndo_iterate_X, Nat.zero_add]

private lemma injective_prodMap_succ :
    Function.Injective (Prod.map (id : ι → ι) Nat.succ) :=
  Function.Injective.prodMap Function.injective_id Nat.succ_injective

/-- Coefficient preservation under `MvPolynomial.differenceEndo`: the coefficient of the shifted
multi-index `d.mapDomain (Prod.map id Nat.succ)` in $\sigma_\iota(P)$ equals
$\sigma(P.\mathrm{coeff}\,d)$. -/
@[simp]
theorem coeff_differenceEndo_mapDomain (σ : R →+* R) (P : MvPolynomial (ι × ℕ) R)
    (d : (ι × ℕ) →₀ ℕ) :
    (differenceEndo ι σ P).coeff (d.mapDomain (Prod.map id Nat.succ)) = σ (P.coeff d) := by
  rw [differenceEndo_eq_rename_comp_map, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, coeff_rename_mapDomain _ injective_prodMap_succ, coeff_map]

/-- Any multi-index $d$ assigning positive exponent $d(i, 0) > 0$ to an order-$0$ jet has zero
coefficient in $\sigma_\iota(P)$. -/
theorem coeff_differenceEndo_eq_zero_of_pos (σ : R →+* R) (P : MvPolynomial (ι × ℕ) R)
    {d : (ι × ℕ) →₀ ℕ} {i : ι} (hd : 0 < d (i, 0)) :
    (differenceEndo ι σ P).coeff d = 0 := by
  rw [differenceEndo_eq_rename_comp_map, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  refine coeff_rename_eq_zero _ _ _ fun u hu ↦ ?_
  exfalso
  have h0 : (u.mapDomain (Prod.map id Nat.succ)) (i, 0) = 0 := by
    refine Finsupp.mapDomain_of_notMem_range u (i, 0) ?_
    rintro ⟨⟨j, n⟩, hjn⟩
    simp [Prod.map] at hjn
  rw [hu] at h0
  omega

/-- Applying `MvPolynomial.differenceEndo` never increases total degree:
$\deg(\sigma_\iota(P)) \le \deg(P)$ for every $P \in R\{X_i\}_{i \in \iota}$. -/
theorem totalDegree_differenceEndo_le (σ : R →+* R) (P : MvPolynomial (ι × ℕ) R) :
    (differenceEndo ι σ P).totalDegree ≤ P.totalDegree := by
  rw [differenceEndo_eq_rename_comp_map, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  exact (totalDegree_rename_le _ _).trans
    (totalDegree_le_of_support_subset (support_map_subset σ P))

/-- When the base endomorphism $\sigma : R \to R$ is injective, `MvPolynomial.differenceEndo`
preserves total degree exactly: $\deg(\sigma_\iota(P)) = \deg(P)$. -/
theorem totalDegree_differenceEndo_of_injective {σ : R →+* R} (hσ : Function.Injective σ)
    (P : MvPolynomial (ι × ℕ) R) :
    (differenceEndo ι σ P).totalDegree = P.totalDegree := by
  classical
  rw [differenceEndo_eq_rename_comp_map, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, totalDegree, totalDegree,
    support_rename_of_injective injective_prodMap_succ, support_map_of_injective P hσ,
    Finset.sup_image]
  refine Finset.sup_congr rfl fun d _ ↦ ?_
  exact Finsupp.sum_mapDomain_index (f := Prod.map id Nat.succ) (h := fun _ e ↦ e)
    (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-- The canonical difference endomorphism $\sigma_\iota$ on `MvPolynomial (ι × ℕ) R` is injective
if and only if $\sigma : R \to R$ is injective. -/
theorem injective_differenceEndo_iff (ι : Type*) (σ : R →+* R) :
    Function.Injective (differenceEndo ι σ) ↔ Function.Injective σ := by
  refine ⟨fun hinj a b hab ↦ ?_, fun hσ P Q hPQ ↦ ?_⟩
  · apply MvPolynomial.C_injective (σ := ι × ℕ)
    apply hinj
    rw [differenceEndo_C, differenceEndo_C, hab]
  · ext d
    apply hσ
    simpa only [coeff_differenceEndo_mapDomain] using
      congrArg (fun F ↦ F.coeff (d.mapDomain (Prod.map id Nat.succ))) hPQ

/-- Over a nontrivial commutative semiring $R$ and a nonempty index set $\iota$, the canonical
difference endomorphism $\sigma_\iota$ is not surjective because $X_{i, 0}$ has no preimage. -/
theorem not_surjective_differenceEndo [Nontrivial R] [Nonempty ι] (σ : R →+* R) :
    ¬ Function.Surjective (differenceEndo ι σ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro hsurj
  obtain ⟨Q, hQ⟩ := hsurj (X (i, 0))
  have h0 : (differenceEndo ι σ Q).coeff (Finsupp.single (i, 0) 1) = 0 :=
    coeff_differenceEndo_eq_zero_of_pos σ Q (i := i) (by simp)
  rw [hQ] at h0
  classical
  simp [coeff_X] at h0

/-- Over a nontrivial commutative semiring $R$ and a nonempty index set $\iota$, the canonical
difference endomorphism $\sigma_\iota$ is not inversive. -/
theorem not_isInversive_differenceEndo [Nontrivial R] [Nonempty ι] (σ : R →+* R) :
    ¬ (differenceEndo ι σ).IsInversive := by
  rw [RingHom.isInversive_iff]
  exact fun h ↦ not_surjective_differenceEndo σ h.2

end DegreeAndInjectivity

/-! ### Universal property and vanishing difference ideals -/

section UniversalProperty

variable {R S ι : Type*} [CommSemiring R] [CommSemiring S]

/-- When $f : R \to S$ satisfies $f \circ \sigma = \tau \circ f$, difference evaluation
`MvPolynomial.differenceEval₂Hom τ f x` intertwines `differenceEndo ι σ` on
`MvPolynomial (ι × ℕ) R` with $\tau$ on $S$. -/
theorem differenceEval₂Hom_comp_differenceEndo {σ : R →+* R} {τ : S →+* S} {f : R →+* S}
    (hf : f.comp σ = τ.comp f) (x : ι → S) :
    (differenceEval₂Hom τ f x).comp (differenceEndo ι σ) =
      τ.comp (differenceEval₂Hom τ f x) := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun ⟨i, n⟩ ↦ ?_
  · simpa only [RingHom.comp_apply, differenceEndo_C, differenceEval₂Hom_C] using
      RingHom.congr_fun hf r
  · simp only [RingHom.comp_apply, differenceEndo_X, differenceEval₂Hom_X,
      Function.iterate_succ_apply']

/-- Pointwise intertwining of `MvPolynomial.differenceEval₂Hom` with
`MvPolynomial.differenceEndo`. -/
theorem differenceEval₂Hom_differenceEndo {σ : R →+* R} {τ : S →+* S} {f : R →+* S}
    (hf : f.comp σ = τ.comp f) (x : ι → S) (P : MvPolynomial (ι × ℕ) R) :
    differenceEval₂Hom τ f x (differenceEndo ι σ P) =
      τ (differenceEval₂Hom τ f x P) :=
  RingHom.congr_fun (differenceEval₂Hom_comp_differenceEndo hf x) P

/-- Iterated intertwining of `MvPolynomial.differenceEval₂Hom` with `(differenceEndo ι σ)^[n]`. -/
theorem differenceEval₂Hom_iterate_differenceEndo {σ : R →+* R} {τ : S →+* S} {f : R →+* S}
    (hf : f.comp σ = τ.comp f) (x : ι → S) (n : ℕ) (P : MvPolynomial (ι × ℕ) R) :
    differenceEval₂Hom τ f x (((differenceEndo ι σ)^[n]) P) =
      (τ^[n]) (differenceEval₂Hom τ f x P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      differenceEval₂Hom_differenceEndo hf, ih]

/-- Uniqueness of difference evaluation: any semiring homomorphism
$\Psi : R\{X_i\}_{i \in \iota} \to S$ extending $f$ on constants, intertwining $\sigma_\iota$ with
$\tau$, and sending $X_i \mapsto x_i$ equals `MvPolynomial.differenceEval₂Hom τ f x`. -/
theorem eq_differenceEval₂Hom_of_comp {σ : R →+* R} {τ : S →+* S} {f : R →+* S} {x : ι → S}
    {Ψ : MvPolynomial (ι × ℕ) R →+* S} (hC : Ψ.comp MvPolynomial.C = f)
    (hσ : Ψ.comp (differenceEndo ι σ) = τ.comp Ψ) (hX : ∀ i : ι, Ψ (diffX R i) = x i) :
    Ψ = differenceEval₂Hom τ f x := by
  have hiter : ∀ (n : ℕ) (P : MvPolynomial (ι × ℕ) R),
      Ψ (((differenceEndo ι σ)^[n]) P) = (τ^[n]) (Ψ P) := fun n P ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact RingHom.congr_fun hσ (((differenceEndo ι σ)^[n]) P)
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun ⟨i, n⟩ ↦ ?_
  · rw [differenceEval₂Hom_C, ← hC, RingHom.comp_apply]
  · rw [differenceEval₂Hom_X, ← differenceEndo_iterate_diffX ι σ n i, hiter, hX]

/-- Universal property of the difference polynomial semiring: for any commutative semirings
$(R, \sigma)$ and $(S, \tau)$, semiring homomorphism $f : R \to S$ satisfying
$f \circ \sigma = \tau \circ f$, and family $x : \iota \to S$, there exists a unique semiring
homomorphism $\Phi : R\{X_i\}_{i \in \iota} \to S$ extending $f$, intertwining $\sigma_\iota$ with
$\tau$, and mapping each primary difference indeterminate $X_i$ to $x_i$. -/
theorem existsUnique_difference_ringHom {σ : R →+* R} {τ : S →+* S} {f : R →+* S}
    (hf : f.comp σ = τ.comp f) (x : ι → S) :
    ∃! Φ : MvPolynomial (ι × ℕ) R →+* S,
      Φ.comp MvPolynomial.C = f ∧
        Φ.comp (differenceEndo ι σ) = τ.comp Φ ∧
        ∀ i : ι, Φ (diffX R i) = x i :=
  ⟨differenceEval₂Hom τ f x,
    ⟨RingHom.ext (differenceEval₂Hom_C τ f x), differenceEval₂Hom_comp_differenceEndo hf x,
      differenceEval₂Hom_diffX τ f x⟩,
    fun _ ⟨hC, hσ, hX⟩ ↦ eq_differenceEval₂Hom_of_comp hC hσ hX⟩

/-- Pointwise intertwining of `MvPolynomial.differenceAeval` with `MvPolynomial.differenceEndo`
when `(algebraMap R S).comp σ = τ.comp (algebraMap R S)`. -/
theorem differenceAeval_differenceEndo [Algebra R S] {σ : R →+* R} {τ : S →+* S}
    (hf : (algebraMap R S).comp σ = τ.comp (algebraMap R S)) (x : ι → S)
    (P : MvPolynomial (ι × ℕ) R) :
    differenceAeval (R := R) τ x (differenceEndo ι σ P) =
      τ (differenceAeval (R := R) τ x P) :=
  differenceEval₂Hom_differenceEndo hf x P

/-- Uniqueness of $R$-algebra difference evaluation: any $R$-algebra homomorphism
$\Psi : R\{X_i\}_{i \in \iota} \to_R S$ intertwining $\sigma_\iota$ with $\tau$ and sending
$X_i \mapsto x_i$ equals `MvPolynomial.differenceAeval τ x`. -/
theorem eq_differenceAeval_of_comp [Algebra R S] {σ : R →+* R} {τ : S →+* S} {x : ι → S}
    {Ψ : MvPolynomial (ι × ℕ) R →ₐ[R] S}
    (hσ : Ψ.toRingHom.comp (differenceEndo ι σ) = τ.comp Ψ.toRingHom)
    (hX : ∀ i : ι, Ψ (diffX R i) = x i) :
    Ψ = differenceAeval (R := R) τ x := by
  apply AlgHom.toRingHom_injective
  change Ψ.toRingHom = (differenceAeval (R := R) τ x).toRingHom
  rw [differenceAeval_toRingHom]
  refine eq_differenceEval₂Hom_of_comp ?_ hσ hX
  ext r
  exact Ψ.commutes r

/-- $R$-algebra universal property of the difference polynomial semiring: when the algebra
structure map satisfies $\alpha_S \circ \sigma = \tau \circ \alpha_S$, for every tuple
$x : \iota \to S$ there exists a unique $R$-algebra homomorphism
$\Phi : R\{X_i\}_{i \in \iota} \to_R S$ intertwining $\sigma_\iota$ with $\tau$ and sending each
$X_i$ to $x_i$. -/
theorem existsUnique_difference_algHom [Algebra R S] {σ : R →+* R} {τ : S →+* S}
    (hf : (algebraMap R S).comp σ = τ.comp (algebraMap R S)) (x : ι → S) :
    ∃! Φ : MvPolynomial (ι × ℕ) R →ₐ[R] S,
      Φ.toRingHom.comp (differenceEndo ι σ) = τ.comp Φ.toRingHom ∧
        ∀ i : ι, Φ (diffX R i) = x i :=
  ⟨differenceAeval (R := R) τ x,
    ⟨differenceEval₂Hom_comp_differenceEndo hf x, differenceAeval_diffX τ x⟩,
    fun _ ⟨hσ, hX⟩ ↦ eq_differenceAeval_of_comp hσ hX⟩

/-- The vanishing difference ideal $I_x := \ker(\mathrm{ev}^{\mathrm{diff}}_{f, x})$ of a tuple
$x : \iota \to S$ in `MvPolynomial (ι × ℕ) R` with respect to $\tau : S \to S$ and $f : R \to S$. -/
noncomputable def vanishingDifferenceIdeal (τ : S →+* S) (f : R →+* S) (x : ι → S) :
    Ideal (MvPolynomial (ι × ℕ) R) :=
  RingHom.ker (differenceEval₂Hom τ f x)

/-- Definitional equality for `MvPolynomial.vanishingDifferenceIdeal`. -/
theorem vanishingDifferenceIdeal_def (τ : S →+* S) (f : R →+* S) (x : ι → S) :
    vanishingDifferenceIdeal τ f x = RingHom.ker (differenceEval₂Hom τ f x) :=
  rfl

/-- A difference polynomial $P$ belongs to `MvPolynomial.vanishingDifferenceIdeal τ f x` if and
only if `differenceEval₂Hom τ f x P = 0`. -/
@[simp, grind =]
theorem mem_vanishingDifferenceIdeal_iff {τ : S →+* S} {f : R →+* S} {x : ι → S}
    {P : MvPolynomial (ι × ℕ) R} :
    P ∈ vanishingDifferenceIdeal τ f x ↔ differenceEval₂Hom τ f x P = 0 :=
  RingHom.mem_ker

/-- When $f \circ \sigma = \tau \circ f$, the vanishing ideal
`MvPolynomial.vanishingDifferenceIdeal τ f x` is a difference ideal of
`(MvPolynomial (ι × ℕ) R, differenceEndo ι σ)`. -/
theorem isDifference_vanishingDifferenceIdeal {σ : R →+* R} {τ : S →+* S} {f : R →+* S}
    (hf : f.comp σ = τ.comp f) (x : ι → S) :
    (vanishingDifferenceIdeal τ f x).IsDifference (differenceEndo ι σ) := by
  rw [vanishingDifferenceIdeal_def, RingHom.ker_eq_comap_bot]
  exact (Ideal.isDifference_bot τ).comap (differenceEval₂Hom_comp_differenceEndo hf x)

/-- When $f \circ \sigma = \tau \circ f$ and $\tau : S \to S$ is injective, the vanishing ideal
`MvPolynomial.vanishingDifferenceIdeal τ f x` is a reflexive difference ideal. -/
theorem isReflexiveDifference_vanishingDifferenceIdeal {σ : R →+* R} {τ : S →+* S} {f : R →+* S}
    (hf : f.comp σ = τ.comp f) (hτ : Function.Injective τ) (x : ι → S) :
    (vanishingDifferenceIdeal τ f x).IsReflexiveDifference (differenceEndo ι σ) := by
  rw [Ideal.isReflexiveDifference_iff]
  intro P
  rw [mem_vanishingDifferenceIdeal_iff, mem_vanishingDifferenceIdeal_iff,
    differenceEval₂Hom_differenceEndo hf]
  exact ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ hτ (by rw [h0, map_zero])⟩

/-- Over a nontrivial domain `[Nontrivial S] [NoZeroDivisors S]`, the vanishing ideal
`MvPolynomial.vanishingDifferenceIdeal τ f x` is a prime ideal. -/
theorem isPrime_vanishingDifferenceIdeal [Nontrivial S] [NoZeroDivisors S]
    (τ : S →+* S) (f : R →+* S) (x : ι → S) :
    (vanishingDifferenceIdeal τ f x).IsPrime := by
  rw [vanishingDifferenceIdeal_def]
  exact RingHom.ker_isPrime (differenceEval₂Hom τ f x)

end UniversalProperty

section VanishingPerfect

/-- Over commutative rings $(R, \sigma)$ and $(S, \tau)$ where $S$ is an integral domain and $\tau$
is injective, if $f \circ \sigma = \tau \circ f$, then `MvPolynomial.vanishingDifferenceIdeal τ f x`
is a perfect difference ideal. -/
theorem isPerfectDifference_vanishingDifferenceIdeal {R S ι : Type*} [CommRing R] [CommRing S]
    [IsDomain S] {σ : R →+* R} {τ : S →+* S} {f : R →+* S} (hf : f.comp σ = τ.comp f)
    (hτ : Function.Injective τ) (x : ι → S) :
    (vanishingDifferenceIdeal τ f x).IsPerfectDifference (differenceEndo ι σ) := by
  have : (vanishingDifferenceIdeal τ f x).IsPrime := isPrime_vanishingDifferenceIdeal τ f x
  exact Ideal.isPerfectDifference_of_isPrime
    (isReflexiveDifference_vanishingDifferenceIdeal hf hτ x)

end VanishingPerfect

/-! ### Inversive hull of a difference polynomial ring via integer-indexed jets -/

section InversiveHull

variable {R : Type*} [CommRing R]

private lemma differenceEquiv_iterate_toBilateralJet (ι : Type*) (τ : R ≃+* R) (k : ℕ)
    (A : MvPolynomial (ι × ℕ) R) :
    ((differenceEquiv ι τ)^[k]) (toBilateralJet R ι A) =
      toBilateralJet R ι (((differenceEndo ι (τ : R →+* R))^[k]) A) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      differenceEquiv_toBilateralJet]

private lemma differenceEquiv_iterate_X (ι : Type*) (τ : R ≃+* R) (k : ℕ) (i : ι) (w : ℤ) :
    ((differenceEquiv ι τ)^[k]) (X (i, w)) = X (i, w + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, differenceEquiv_X, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma differenceEquiv_symm_iterate_X (ι : Type*) (τ : R ≃+* R) (k : ℕ) (i : ι) (w : ℤ) :
    (((differenceEquiv ι τ).symm)^[k]) (X (i, w)) = X (i, w - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, differenceEquiv_symm_X, Nat.cast_add, Nat.cast_one,
      sub_sub]

private lemma differenceEquiv_iterate_symm_cancel (ι : Type*) (τ : R ≃+* R) (k : ℕ)
    (Q : MvPolynomial (ι × ℤ) R) :
    ((differenceEquiv ι τ)^[k]) ((((differenceEquiv ι τ).symm)^[k]) Q) = Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      ih ((differenceEquiv ι τ).symm Q), RingEquiv.apply_symm_apply]

private lemma exists_shift_mem_range_toBilateralJet (ι : Type*) (τ : R ≃+* R)
    (Q : MvPolynomial (ι × ℤ) R) :
    ∃ (m : ℕ) (P : MvPolynomial (ι × ℕ) R),
      ((differenceEquiv ι τ)^[m]) Q = toBilateralJet R ι P := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    exact ⟨0, C r, by simp⟩
  | add Q₁ Q₂ ih₁ ih₂ =>
    obtain ⟨m₁, P₁, h₁⟩ := ih₁
    obtain ⟨m₂, P₂, h₂⟩ := ih₂
    refine ⟨m₁ + m₂, ((differenceEndo ι (τ : R →+* R))^[m₂]) P₁ +
      ((differenceEndo ι (τ : R →+* R))^[m₁]) P₂, ?_⟩
    rw [iterate_map_add, Nat.add_comm m₁ m₂, Function.iterate_add_apply, h₁,
      differenceEquiv_iterate_toBilateralJet]
    conv_lhs =>
      rhs
      rw [Nat.add_comm m₂ m₁, Function.iterate_add_apply, h₂,
        differenceEquiv_iterate_toBilateralJet]
    rw [map_add]
  | mul_X Q p ih =>
    rcases p with ⟨i, z⟩
    obtain ⟨m₁, P₁, h₁⟩ := ih
    let m₂ : ℕ := (-z).toNat
    have hz : 0 ≤ z + (m₁ + m₂ : ℕ) := by
      have hm₂ : -z ≤ (m₂ : ℤ) := Int.self_le_toNat (-z)
      omega
    refine ⟨m₁ + m₂,
      ((differenceEndo ι (τ : R →+* R))^[m₂]) P₁ * X (i, (z + (m₁ + m₂ : ℕ)).toNat), ?_⟩
    rw [iterate_map_mul, differenceEquiv_iterate_X, map_mul,
      ← differenceEquiv_iterate_toBilateralJet]
    conv_lhs =>
      lhs
      rw [Nat.add_comm m₁ m₂, Function.iterate_add_apply, h₁]
    congr 1
    rw [toBilateralJet_X, Int.toNat_of_nonneg hz]

/-- Canonical ring isomorphism
$\widehat{\eta} : (R\{X_i\}_{i \in \iota})^{\mathrm{inv}}_{\tau_\iota} \xrightarrow{\sim}
R[X_{i, z} \mid (i, z) \in \iota \times \mathbb{Z}]$ identifying the colimit inversive hull of
`MvPolynomial (ι × ℕ) R` along `differenceEndo ι (τ : R →+* R)` with the bilateral integer-jet
polynomial ring `MvPolynomial (ι × ℤ) R`, sending `[(P, m)]` to
$\widetilde{\tau}_\iota^{-m}(\eta(P))$. -/
noncomputable irreducible_def differenceInversiveHullEquiv (ι : Type*) (τ : R ≃+* R) :
    (differenceEndo ι (τ : R →+* R)).InversiveHull ≃+* MvPolynomial (ι × ℤ) R :=
  RingEquiv.ofBijective
    ((differenceEndo ι (τ : R →+* R)).inversiveHullLift (differenceEquiv ι τ) (toBilateralJet R ι)
      (differenceEquiv_comp_toBilateralJet ι τ).symm)
    ⟨(injective_iff_map_eq_zero _).mpr fun u hu ↦ by
      rcases RingHom.InversiveHull.exists_rep u with ⟨P, m, rfl⟩
      rw [RingHom.inversiveHullLift_mk] at hu
      have hηP : toBilateralJet R ι P = 0 := by
        have hm := congrArg ((differenceEquiv ι τ)^[m]) hu
        simpa only [differenceEquiv_iterate_symm_cancel, iterate_map_zero] using hm
      have hP0 : P = 0 := injective_toBilateralJet R ι (by rw [hηP, map_zero])
      rw [hP0, RingHom.InversiveHull.mk_zero],
    fun Q ↦ by
      obtain ⟨m, P, hP⟩ := exists_shift_mem_range_toBilateralJet ι τ Q
      refine ⟨RingHom.InversiveHull.mk (differenceEndo ι (τ : R →+* R)) P m, ?_⟩
      rw [RingHom.inversiveHullLift_mk, ← hP]
      exact Function.RightInverse.iterate (differenceEquiv ι τ).left_inv m Q⟩

/-- Underlying `RingHom` of `MvPolynomial.differenceInversiveHullEquiv` in terms of
`RingHom.inversiveHullLift`. -/
theorem differenceInversiveHullEquiv_toRingHom (ι : Type*) (τ : R ≃+* R) :
    (differenceInversiveHullEquiv ι τ).toRingHom =
      (differenceEndo ι (τ : R →+* R)).inversiveHullLift (differenceEquiv ι τ) (toBilateralJet R ι)
        (differenceEquiv_comp_toBilateralJet ι τ).symm := by
  rw [differenceInversiveHullEquiv_def]
  rfl

/-- `MvPolynomial.differenceInversiveHullEquiv` maps a formal iterate class `[(P, m)]` to
$\widetilde{\tau}_\iota^{-m}(\eta(P))$. -/
@[simp, grind =]
theorem differenceInversiveHullEquiv_mk (ι : Type*) (τ : R ≃+* R)
    (P : MvPolynomial (ι × ℕ) R) (m : ℕ) :
    differenceInversiveHullEquiv ι τ
      (RingHom.InversiveHull.mk (differenceEndo ι (τ : R →+* R)) P m) =
      (((differenceEquiv ι τ).symm)^[m]) (toBilateralJet R ι P) := by
  rw [differenceInversiveHullEquiv_def]
  rfl

/-- `MvPolynomial.differenceInversiveHullEquiv` extends `MvPolynomial.toBilateralJet` along the
canonical embedding into the inversive hull. -/
@[simp]
theorem differenceInversiveHullEquiv_toInversiveHull (ι : Type*) (τ : R ≃+* R)
    (P : MvPolynomial (ι × ℕ) R) :
    differenceInversiveHullEquiv ι τ ((differenceEndo ι (τ : R →+* R)).toInversiveHull P) =
      toBilateralJet R ι P := by
  rw [RingHom.toInversiveHull_apply, differenceInversiveHullEquiv_mk, Function.iterate_zero_apply]

/-- `(MvPolynomial.differenceInversiveHullEquiv ι τ).symm` pulls back `toBilateralJet R ι P` to
`(differenceEndo ι (τ : R →+* R)).toInversiveHull P`. -/
@[simp]
theorem differenceInversiveHullEquiv_symm_toBilateralJet (ι : Type*) (τ : R ≃+* R)
    (P : MvPolynomial (ι × ℕ) R) :
    (differenceInversiveHullEquiv ι τ).symm (toBilateralJet R ι P) =
      (differenceEndo ι (τ : R →+* R)).toInversiveHull P :=
  (differenceInversiveHullEquiv ι τ).symm_apply_eq.mpr
    (differenceInversiveHullEquiv_toInversiveHull ι τ P).symm

/-- `(MvPolynomial.differenceInversiveHullEquiv ι τ).symm` maps $C(r)$ to the base constant
in the inversive hull. -/
@[simp, grind =]
theorem differenceInversiveHullEquiv_symm_C (ι : Type*) (τ : R ≃+* R) (r : R) :
    (differenceInversiveHullEquiv ι τ).symm (C r) =
      (differenceEndo ι (τ : R →+* R)).toInversiveHull (C r) := by
  rw [← toBilateralJet_C R ι r, differenceInversiveHullEquiv_symm_toBilateralJet]

/-- Explicit formula for `(MvPolynomial.differenceInversiveHullEquiv ι τ).symm` on an arbitrary
integer-order jet indeterminate $X_{i, z}$. -/
@[simp, grind =]
theorem differenceInversiveHullEquiv_symm_X (ι : Type*) (τ : R ≃+* R) (i : ι) (z : ℤ) :
    (differenceInversiveHullEquiv ι τ).symm (X (i, z)) =
      RingHom.InversiveHull.mk (differenceEndo ι (τ : R →+* R))
        (X (i, (z + (-z).toNat).toNat)) (-z).toNat := by
  apply (differenceInversiveHullEquiv ι τ).injective
  rw [RingEquiv.apply_symm_apply, differenceInversiveHullEquiv_mk, toBilateralJet_X,
    differenceEquiv_symm_iterate_X]
  have hz : 0 ≤ z + ((-z).toNat : ℤ) := by
    have hm : -z ≤ ((-z).toNat : ℤ) := Int.self_le_toNat (-z)
    omega
  rw [Int.toNat_of_nonneg hz, add_sub_cancel_right]

/-- `MvPolynomial.differenceInversiveHullEquiv` intertwines the canonical inversive-hull
automorphism `(differenceEndo ι (τ : R →+* R)).inversiveHullAut` with `differenceEquiv ι τ`. -/
@[simp]
theorem differenceInversiveHullEquiv_inversiveHullAut (ι : Type*) (τ : R ≃+* R)
    (u : (differenceEndo ι (τ : R →+* R)).InversiveHull) :
    differenceInversiveHullEquiv ι τ ((differenceEndo ι (τ : R →+* R)).inversiveHullAut u) =
      differenceEquiv ι τ (differenceInversiveHullEquiv ι τ u) := by
  have hcomp := (differenceEndo ι (τ : R →+* R)).inversiveHullLift_comp_inversiveHullAut
    (differenceEquiv ι τ) (toBilateralJet R ι) (differenceEquiv_comp_toBilateralJet ι τ).symm
  rw [← differenceInversiveHullEquiv_toRingHom ι τ] at hcomp
  exact RingHom.congr_fun hcomp u

/-- `(MvPolynomial.differenceInversiveHullEquiv ι τ).symm` intertwines `differenceEquiv ι τ`
with `(differenceEndo ι (τ : R →+* R)).inversiveHullAut`. -/
@[simp]
theorem differenceInversiveHullEquiv_symm_differenceEquiv (ι : Type*) (τ : R ≃+* R)
    (Q : MvPolynomial (ι × ℤ) R) :
    (differenceInversiveHullEquiv ι τ).symm (differenceEquiv ι τ Q) =
      (differenceEndo ι (τ : R →+* R)).inversiveHullAut
        ((differenceInversiveHullEquiv ι τ).symm Q) := by
  apply (differenceInversiveHullEquiv ι τ).injective
  rw [RingEquiv.apply_symm_apply, differenceInversiveHullEquiv_inversiveHullAut,
    RingEquiv.apply_symm_apply]

end InversiveHull

/-! ### Concrete nontrivial witnesses over `ℚ` -/

section SeparationWitnesses

/-- The first-order linear difference polynomial $X_{0, 1} - X_{0, 0}$ in
`MvPolynomial (Fin 2 × ℕ) ℚ` cutting out fixed points in coordinate $0$. -/
noncomputable def ratFixedLinearDiffPoly : MvPolynomial (Fin 2 × ℕ) ℚ :=
  X (0, 1) - diffX ℚ 0

/-- Definitional equality for `MvPolynomial.ratFixedLinearDiffPoly`. -/
theorem ratFixedLinearDiffPoly_def :
    ratFixedLinearDiffPoly = (X (0, 1) - diffX ℚ 0 : MvPolynomial (Fin 2 × ℕ) ℚ) :=
  rfl

/-- Under `RingHom.polyRatShiftEndo` ($t \mapsto t + 1$ on $\mathbb{Q}[t]$), evaluating at the
constant tuple $x = (1, 0)$ annihilates `ratFixedLinearDiffPoly` because $1$ is fixed by the
shift. -/
theorem ratFixedLinearDiffPoly_mem_vanishingDifferenceIdeal :
    ratFixedLinearDiffPoly ∈
      vanishingDifferenceIdeal RingHom.polyRatShiftEndo
        (Polynomial.C : ℚ →+* Polynomial ℚ) ![1, 0] := by
  rw [mem_vanishingDifferenceIdeal_iff, ratFixedLinearDiffPoly_def, map_sub,
    differenceEval₂Hom_X, differenceEval₂Hom_diffX]
  simp

/-- Under `RingHom.polyRatShiftEndo` ($t \mapsto t + 1$ on $\mathbb{Q}[t]$), evaluating at the
non-fixed tuple $x = (t, 0)$ annihilates the inhomogeneous difference polynomial
$X_{0, 1} - X_{0, 0} - 1$. -/
theorem ratShiftLinearDiffPoly_mem_vanishingDifferenceIdeal :
    (X (0, 1) - diffX ℚ 0 - C 1 : MvPolynomial (Fin 2 × ℕ) ℚ) ∈
      vanishingDifferenceIdeal RingHom.polyRatShiftEndo
        (Polynomial.C : ℚ →+* Polynomial ℚ) ![Polynomial.X, 0] := by
  rw [mem_vanishingDifferenceIdeal_iff, map_sub, map_sub, differenceEval₂Hom_X,
    differenceEval₂Hom_diffX, differenceEval₂Hom_C, Function.iterate_one, Matrix.cons_val_zero,
    RingHom.polyRatShiftEndo_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X,
    map_one]
  ring

/-- Under `RingHom.polyRatShiftEndo` ($t \mapsto t + 1$ on $\mathbb{Q}[t]$), evaluating at the
non-fixed tuple $x = (t, 0)$ does not annihilate `ratFixedLinearDiffPoly` because
$(t + 1) - t = 1 \ne 0$. -/
theorem ratFixedLinearDiffPoly_notMem_vanishingDifferenceIdeal :
    ratFixedLinearDiffPoly ∉
      vanishingDifferenceIdeal RingHom.polyRatShiftEndo
        (Polynomial.C : ℚ →+* Polynomial ℚ) ![Polynomial.X, 0] := by
  rw [mem_vanishingDifferenceIdeal_iff, ratFixedLinearDiffPoly_def, map_sub,
    differenceEval₂Hom_X, differenceEval₂Hom_diffX, Function.iterate_one, Matrix.cons_val_zero,
    RingHom.polyRatShiftEndo_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X,
    add_sub_cancel_left]
  exact one_ne_zero

/-- The vanishing ideal of $(t, 0)$ in `MvPolynomial (Fin 2 × ℕ) ℚ` under
`RingHom.polyRatShiftEndo` is a perfect difference ideal. -/
theorem isPerfectDifference_vanishingDifferenceIdeal_rat :
    (vanishingDifferenceIdeal RingHom.polyRatShiftEndo
      (Polynomial.C : ℚ →+* Polynomial ℚ)
      (![Polynomial.X, 0] : Fin 2 → Polynomial ℚ)).IsPerfectDifference
      (differenceEndo (Fin 2) (RingHom.id ℚ)) := by
  refine isPerfectDifference_vanishingDifferenceIdeal ?_
    RingHom.isInversive_polyRatShiftEndo.injective _
  ext r
  simp [RingHom.polyRatShiftEndo_def]

/-- Explicit negative-order jet witness: in the inversive hull of `MvPolynomial (Fin 2 × ℕ) ℚ`
over `RingEquiv.refl ℚ`, the formal preimage `InversiveHull.mk _ (diffX ℚ 0) 1` maps under
`differenceInversiveHullEquiv` to the negative-order jet indeterminate $X_{0, -1}$. -/
theorem differenceInversiveHullEquiv_mk_diffX_one :
    differenceInversiveHullEquiv (Fin 2) (RingEquiv.refl ℚ)
      (RingHom.InversiveHull.mk (differenceEndo (Fin 2) (RingEquiv.refl ℚ : ℚ →+* ℚ))
        (diffX ℚ 0) 1) =
      (X (0, -1) : MvPolynomial (Fin 2 × ℤ) ℚ) := by
  rw [differenceInversiveHullEquiv_mk, toBilateralJet_diffX, Function.iterate_one,
    differenceEquiv_symm_X, zero_sub]

/-- Conversely, the inverse isomorphism
`(differenceInversiveHullEquiv (Fin 2) (RingEquiv.refl ℚ)).symm` maps the negative-order jet
$X_{0, -1}$ to `InversiveHull.mk _ (diffX ℚ 0) 1`. -/
theorem differenceInversiveHullEquiv_symm_neg_one_jet :
    (differenceInversiveHullEquiv (Fin 2) (RingEquiv.refl ℚ)).symm
      (X (0, -1) : MvPolynomial (Fin 2 × ℤ) ℚ) =
      RingHom.InversiveHull.mk (differenceEndo (Fin 2) (RingEquiv.refl ℚ : ℚ →+* ℚ))
        (diffX ℚ 0) 1 :=
  (differenceInversiveHullEquiv (Fin 2) (RingEquiv.refl ℚ)).symm_apply_eq.mpr
    differenceInversiveHullEquiv_mk_diffX_one.symm

end SeparationWitnesses

end MvPolynomial
