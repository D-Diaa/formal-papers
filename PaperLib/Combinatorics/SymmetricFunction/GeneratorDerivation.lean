module

public import PaperLib.Combinatorics.SymmetricFunction.PowerSumGenerators
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Combinatorics.Young.Corner

/-!
# Generator Derivations, Euler Grading, and Box-Removing Skewing on `SymmetricFunction`

This module constructs $R$-derivations on `TauCeti.SymmetricFunction R` from prescribed values on
polynomial generator families and proves the box-removal rule on Schur functions:

1. **Elementary generator derivations (`SymDerivation.esymmDerivation`)**: over any commutative
   ring $R$, every sequence $(y_r)_{r \in \mathbb{N}}$ in $\Lambda_R$ uniquely determines an
   $R$-derivation sending $e_{r+1} \mapsto y_r$ (`SymDerivation.derivation_ext_esymm`).
2. **Power-sum generator derivations (`SymDerivation.psumDerivation`, `SymDerivation.pderivPsum`)**:
   over any commutative $\mathbb{Q}$-algebra $R$, every sequence $(z_n)_{n \in \mathbb{N}_+}$ in
   $\Lambda_R$ uniquely determines an $R$-derivation sending $p_n \mapsto z_n$
   (`SymDerivation.derivation_ext_psum`), yielding in particular $\partial / \partial p_k$.
3. **Euler degree derivation (`SymDerivation.eulerDerivation`)**: the grading derivation acting by
   $n$ in homogeneous degree $n$, agreeing over $\mathbb{Q}$-algebras with
   $\sum_{n \ge 1} n p_n \frac{\partial}{\partial p_n}$.
4. **Ring-general box-removal derivation (`SymDerivation.skewingOne`)**: constructed via the
   bialgebra coproduct as $(\mathrm{id} \otimes \ell_1) \circ \Delta$ where
   $\ell_1(f) = [X_0^1] \pi_1(f)$, agreeing over $\mathbb{Q}$-algebras with
   $\partial / \partial p_1$ and acting on every Schur function $s_\mu$ by removing one corner box:
   $\mathrm{skewingOne}(s_\mu) = \sum_{c \in \mu.\mathrm{corners}} s_{\mu.\mathrm{erase}\, c}$.

## Main declarations

- `SymDerivation.transportDerivation`, `SymDerivation.transportDerivation_apply`
- `SymDerivation.esymmDerivation`, `SymDerivation.esymmDerivation_of_stableEsymm_succ`,
  `SymDerivation.derivation_ext_esymm`
- `SymDerivation.psumDerivation`, `SymDerivation.psumDerivation_of_stablePsum`,
  `SymDerivation.derivation_ext_psum`, `SymDerivation.pderivPsum`,
  `SymDerivation.pderivPsum_of_stablePsum`
- `SymDerivation.eulerDerivation`, `SymDerivation.eulerDerivation_of`,
  `SymDerivation.eulerDerivation_eq_psumDerivation`
- `SymDerivation.skewingOne`, `SymDerivation.pderivPsum_one_eq_skewingOne`,
  `SymDerivation.skewingOne_of_stableSchur_shapePartition`,
  `SymDerivation.pderivPsum_one_of_stableSchur_shapePartition`
-/

public section

namespace SymDerivation

open TauCeti DirectSum Finset MvPolynomial TensorProduct
open TauCeti.SymmetricFunction

/-! ### 1. Transporting derivations across algebra equivalences -/

/-- Transport an $R$-derivation $D : A \to A$ across an $R$-algebra equivalence $e : A \simeq_R B$
via $b \mapsto e(D(e^{-1}(b)))$. -/
noncomputable def transportDerivation {R A B : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B) (D : Derivation R A A) :
    Derivation R B B where
  toLinearMap := e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change e (D (e.symm (a * b))) = a • e (D (e.symm b)) + b • e (D (e.symm a))
    rw [map_mul, D.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, e.apply_symm_apply]

/-- Unfolding identity for `SymDerivation.transportDerivation`. -/
theorem transportDerivation_def {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B) (D : Derivation R A A) (b : B) :
    transportDerivation e D b = e (D (e.symm b)) := by
  rw [transportDerivation]; rfl

@[simp, grind =]
theorem transportDerivation_apply {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B) (D : Derivation R A A) (b : B) :
    transportDerivation e D b = e (D (e.symm b)) :=
  transportDerivation_def e D b

/-! ### 2. Elementary and power-sum generator derivations -/

section GeneratorDerivations

variable {R : Type*} [CommRing R]

/-- Unique $R$-derivation of $\Lambda_R$ sending $e_{r+1} \mapsto y_r$ for all
$r \in \mathbb{N}$. -/
noncomputable def esymmDerivation (y : ℕ → SymmetricFunction R) :
    Derivation R (SymmetricFunction R) (SymmetricFunction R) :=
  transportDerivation (SymmetricFunction.esymmAlgEquiv R)
    (MvPolynomial.mkDerivation R fun r ↦ (SymmetricFunction.esymmAlgEquiv R).symm (y r))

/-- Unfolding identity for `SymDerivation.esymmDerivation`. -/
theorem esymmDerivation_def (y : ℕ → SymmetricFunction R) :
    esymmDerivation y =
      transportDerivation (SymmetricFunction.esymmAlgEquiv R)
        (MvPolynomial.mkDerivation R fun r ↦ (SymmetricFunction.esymmAlgEquiv R).symm (y r)) := by
  rw [esymmDerivation]

@[simp, grind =]
theorem esymmDerivation_of_stableEsymm_succ (y : ℕ → SymmetricFunction R) (r : ℕ) :
    esymmDerivation y (DirectSum.of _ (r + 1) (stableEsymm R (r + 1))) = y r := by
  rw [esymmDerivation_def, transportDerivation_apply,
    SymmetricFunction.esymmAlgEquiv_symm_of_stableEsymm, MvPolynomial.mkDerivation_X,
    AlgEquiv.apply_symm_apply]

/-- Two $R$-derivations of $\Lambda_R$ coincide iff they agree on $e_{r+1}$ for all
$r \in \mathbb{N}$. -/
theorem derivation_ext_esymm {D₁ D₂ : Derivation R (SymmetricFunction R) (SymmetricFunction R)}
    (h : ∀ r : ℕ, D₁ (DirectSum.of _ (r + 1) (stableEsymm R (r + 1))) =
      D₂ (DirectSum.of _ (r + 1) (stableEsymm R (r + 1)))) : D₁ = D₂ := by
  have hp :
      transportDerivation (SymmetricFunction.esymmAlgEquiv R).symm D₁ =
        transportDerivation (SymmetricFunction.esymmAlgEquiv R).symm D₂ := by
    refine MvPolynomial.derivation_ext fun r ↦ ?_
    simp only [transportDerivation_apply, AlgEquiv.symm_symm, SymmetricFunction.esymmAlgEquiv_apply,
      SymmetricFunction.esymmAlgHom_X, h r]
  refine Derivation.ext fun x ↦ ?_
  have hx := DFunLike.congr_fun hp ((SymmetricFunction.esymmAlgEquiv R).symm x)
  simp only [transportDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply] at hx
  exact (SymmetricFunction.esymmAlgEquiv R).symm.injective hx

/-- Over a commutative $\mathbb{Q}$-algebra $R$, the unique $R$-derivation of $\Lambda_R$ sending
$p_n \mapsto z_n$ for every $n \in \mathbb{N}_+$. -/
noncomputable def psumDerivation [Algebra ℚ R] (z : ℕ+ → SymmetricFunction R) :
    Derivation R (SymmetricFunction R) (SymmetricFunction R) :=
  transportDerivation (SymPowerSum.psumAlgEquiv R)
    (MvPolynomial.mkDerivation R fun n ↦ (SymPowerSum.psumAlgEquiv R).symm (z n))

/-- Unfolding identity for `SymDerivation.psumDerivation`. -/
theorem psumDerivation_def [Algebra ℚ R] (z : ℕ+ → SymmetricFunction R) :
    psumDerivation z =
      transportDerivation (SymPowerSum.psumAlgEquiv R)
        (MvPolynomial.mkDerivation R fun n ↦ (SymPowerSum.psumAlgEquiv R).symm (z n)) := by
  rw [psumDerivation]

@[simp, grind =]
theorem psumDerivation_of_stablePsum [Algebra ℚ R] (z : ℕ+ → SymmetricFunction R) (n : ℕ+) :
    psumDerivation z (DirectSum.of _ (n : ℕ) (stablePsum R n.ne_zero)) = z n := by
  rw [psumDerivation_def, transportDerivation_apply, SymPowerSum.psumAlgEquiv_symm_of_stablePsum,
    MvPolynomial.mkDerivation_X, AlgEquiv.apply_symm_apply]

/-- Over a commutative $\mathbb{Q}$-algebra $R$, two $R$-derivations of $\Lambda_R$ coincide iff
they agree on $p_n$ for all $n \in \mathbb{N}_+$. -/
theorem derivation_ext_psum [Algebra ℚ R]
    {D₁ D₂ : Derivation R (SymmetricFunction R) (SymmetricFunction R)}
    (h : ∀ n : ℕ+, D₁ (DirectSum.of _ (n : ℕ) (stablePsum R n.ne_zero)) =
      D₂ (DirectSum.of _ (n : ℕ) (stablePsum R n.ne_zero))) : D₁ = D₂ := by
  have hp :
      transportDerivation (SymPowerSum.psumAlgEquiv R).symm D₁ =
        transportDerivation (SymPowerSum.psumAlgEquiv R).symm D₂ := by
    refine MvPolynomial.derivation_ext fun n ↦ ?_
    simp only [transportDerivation_apply, AlgEquiv.symm_symm, SymPowerSum.psumAlgEquiv_apply,
      SymPowerSum.psumAlgHom_X, h n]
  refine Derivation.ext fun x ↦ ?_
  have hx := DFunLike.congr_fun hp ((SymPowerSum.psumAlgEquiv R).symm x)
  simp only [transportDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply] at hx
  exact (SymPowerSum.psumAlgEquiv R).symm.injective hx

variable (R) in
/-- Partial derivative $\partial / \partial p_k$ on $\Lambda_R$ over a commutative
$\mathbb{Q}$-algebra $R$, sending $p_n \mapsto \delta_{n, k}$. -/
noncomputable def pderivPsum [Algebra ℚ R] (k : ℕ+) :
    Derivation R (SymmetricFunction R) (SymmetricFunction R) :=
  psumDerivation fun n ↦ if n = k then 1 else 0

variable (R) in
/-- Unfolding identity for `SymDerivation.pderivPsum`. -/
theorem pderivPsum_def [Algebra ℚ R] (k : ℕ+) :
    pderivPsum R k = psumDerivation fun n ↦ if n = k then 1 else 0 := by
  rw [pderivPsum]

@[simp, grind =]
theorem pderivPsum_of_stablePsum [Algebra ℚ R] (k n : ℕ+) :
    pderivPsum R k (DirectSum.of _ (n : ℕ) (stablePsum R n.ne_zero)) =
      if n = k then 1 else 0 := by
  rw [pderivPsum_def, psumDerivation_of_stablePsum]

end GeneratorDerivations

/-! ### 3. Euler degree derivation -/

section EulerDerivation

variable (R : Type*) [CommRing R]

private noncomputable def eulerLinearMap : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  DirectSum.toModule R ℕ _ fun n ↦
    (n : R) • DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n

private lemma eulerLinearMap_of (n : ℕ) (f : stableSymmetricSubmodule R n) :
    eulerLinearMap R (DirectSum.of _ n f) = (n : R) • DirectSum.of _ n f := by
  change eulerLinearMap R (DirectSum.lof R ℕ _ n f) = _
  rw [eulerLinearMap, DirectSum.toModule_lof, LinearMap.smul_apply]
  rfl

/-- The *Euler degree derivation* on $\Lambda_R$, multiplying every homogeneous element of degree
$n$ by $n$. -/
noncomputable def eulerDerivation : Derivation R (SymmetricFunction R) (SymmetricFunction R) where
  toLinearMap := eulerLinearMap R
  map_one_eq_zero' := by
    rw [← of_stableSymmetricOne, eulerLinearMap_of, Nat.cast_zero, zero_smul]
  leibniz' a b := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy =>
      change eulerLinearMap R ((x + y) * b) =
        (x + y) * eulerLinearMap R b + b * eulerLinearMap R (x + y)
      rw [add_mul, map_add, map_add, hx, hy, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    | of m f =>
      induction b using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy =>
        change eulerLinearMap R (DirectSum.of _ m f * (x + y)) =
          DirectSum.of _ m f * eulerLinearMap R (x + y) +
            (x + y) * eulerLinearMap R (DirectSum.of _ m f)
        rw [mul_add, map_add, map_add, hx, hy, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      | of n g =>
        change eulerLinearMap R (DirectSum.of _ m f * DirectSum.of _ n g) =
          DirectSum.of _ m f * eulerLinearMap R (DirectSum.of _ n g) +
            DirectSum.of _ n g * eulerLinearMap R (DirectSum.of _ m f)
        rw [DirectSum.of_mul_of, eulerLinearMap_of, eulerLinearMap_of, eulerLinearMap_of,
          ← DirectSum.of_mul_of, Nat.cast_add, add_smul]
        simp only [Algebra.smul_def]
        ring

/-- Underlying linear map of `SymDerivation.eulerDerivation`. -/
theorem eulerDerivation_def :
    (eulerDerivation R).toLinearMap =
      DirectSum.toModule R ℕ _ fun n ↦
        (n : R) • DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n := by
  unfold eulerDerivation eulerLinearMap
  rfl

variable {R} in
@[simp, grind =]
theorem eulerDerivation_of (n : ℕ) (f : stableSymmetricSubmodule R n) :
    eulerDerivation R (DirectSum.of _ n f) = (n : R) • DirectSum.of _ n f :=
  eulerLinearMap_of R n f

/-- Over a commutative $\mathbb{Q}$-algebra $R$, `eulerDerivation R` agrees with
$\sum_{n \ge 1} n p_n \frac{\partial}{\partial p_n}$. -/
theorem eulerDerivation_eq_psumDerivation [Algebra ℚ R] :
    eulerDerivation R =
      psumDerivation fun n : ℕ+ ↦
        ((n : ℕ) : R) • DirectSum.of _ (n : ℕ) (stablePsum R n.ne_zero) := by
  refine derivation_ext_psum fun n ↦ ?_
  rw [eulerDerivation_of, psumDerivation_of_stablePsum]

end EulerDerivation

/-! ### 4. Ring-general box-removing skewing derivation -/

section BoxRemoval

variable (R : Type*) [CommRing R]

private noncomputable def linearCoordOne : SymmetricFunction R →ₗ[R] R :=
  (MvPolynomial.lcoeff R (Finsupp.single (0 : Fin 1) 1)).comp (specialization R 1).toLinearMap

private lemma linearCoordOne_apply (x : SymmetricFunction R) :
    linearCoordOne R x = (specialization R 1 x).coeff (Finsupp.single (0 : Fin 1) 1) := rfl

private lemma coeff_zero_specialization_one (x : SymmetricFunction R) :
    (specialization R 1 x).coeff 0 = Coalgebra.counit (R := R) x := by
  have h0 := aeval_snoc_zero_specialization (R := R) 0 x
  rw [show Fin.snoc _ _ = (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 0) R)) from
    funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i] at h0
  change aeval (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 0) R)) (specialization R 1 x) =
    specialization R 0 x at h0
  have hc := congrArg (fun p : MvPolynomial (Fin 0) R ↦ p.coeff 0) (C_counit R x)
  rw [coeff_C, ite_eq_left rfl, ← h0] at hc
  rw [hc]
  induction (specialization R 1 x) using MvPolynomial.induction_on' with
  | monomial u r =>
    by_cases hu : u = 0
    · subst hu
      simp
    · have h0u : u 0 ≠ 0 := fun h00 ↦ hu (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; exact h00)
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_unique,
        Subsingleton.elim (default : Fin 1) 0, zero_pow h0u, mul_zero, coeff_monomial]
      simp [hu]
  | add p q hp hq =>
    simp [AddMonoidAlgebra.coeff_add, hp, hq]

private lemma antidiagonal_single_fin_one :
    Finset.antidiagonal (Finsupp.single (0 : Fin 1) 1) =
      {(Finsupp.single (0 : Fin 1) 1, 0), (0, Finsupp.single (0 : Fin 1) 1)} := by
  ext ⟨u, v⟩
  simp only [mem_antidiagonal, mem_insert, mem_singleton, Prod.mk.injEq, Finsupp.ext_iff,
    Fin.forall_fin_one, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply]
  omega

private lemma linearCoordOne_mul (a b : SymmetricFunction R) :
    linearCoordOne R (a * b) =
      linearCoordOne R a * Coalgebra.counit b + Coalgebra.counit a * linearCoordOne R b := by
  rw [linearCoordOne_apply, map_mul, coeff_mul, antidiagonal_single_fin_one, sum_pair]
  · rw [coeff_zero_specialization_one R b, coeff_zero_specialization_one R a]
    rfl
  · intro h
    have h1 := Finsupp.ext_iff.mp (congrArg Prod.fst h) 0
    simp at h1

private lemma linearCoordOne_one : linearCoordOne R 1 = 0 := by
  rw [linearCoordOne_apply, map_one, coeff_one, ite_eq_right_iff]
  intro h
  have h0 := Finsupp.ext_iff.mp h.symm 0
  simp at h0

private noncomputable def contractRight {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]
    (φ : A →ₗ[S] S) : (A ⊗[S] A) →ₗ[S] A :=
  TensorProduct.lift (((LinearMap.lsmul S A).flip).compl₂ φ)

private lemma contractRight_tmul {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]
    (φ : A →ₗ[S] S) (u v : A) :
    contractRight φ (u ⊗ₜ[S] v) = φ v • u := rfl

private lemma contractRight_counit_comul {S A : Type*} [CommRing S] [CommRing A] [Bialgebra S A]
    (x : A) :
    contractRight (Coalgebra.counit (R := S) (A := A)) (Coalgebra.comul (R := S) x) = x := by
  have hcomp :
      contractRight (Coalgebra.counit (R := S) (A := A)) =
        (TensorProduct.rid S A).toLinearMap ∘ₗ
          LinearMap.lTensor A (Coalgebra.counit (R := S) (A := A)) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have hx := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := S) (A := A)) x
  simp only [LinearMap.comp_apply] at hx
  rw [hcomp, LinearMap.comp_apply, hx]
  simp [TensorProduct.mk_apply]

private lemma contractRight_mul_of_counit_leibniz {S A : Type*} [CommRing S] [CommRing A]
    [Algebra S A] (φ ε : A →ₗ[S] S)
    (hφ : ∀ v₁ v₂ : A, φ (v₁ * v₂) = φ v₁ * ε v₂ + ε v₁ * φ v₂)
    (t₁ t₂ : A ⊗[S] A) :
    contractRight φ (t₁ * t₂) =
      contractRight ε t₁ * contractRight φ t₂ + contractRight ε t₂ * contractRight φ t₁ := by
  have hsmul (r : S) (u : A) : r • u = algebraMap S A r * u := Algebra.smul_def r u
  refine TensorProduct.inductionOn t₁ (fun u₁ v₁ ↦ ?_) (fun x y hx hy ↦ ?_)
  · refine TensorProduct.inductionOn t₂ (fun u₂ v₂ ↦ ?_) (fun x y hx hy ↦ ?_)
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, contractRight_tmul, hφ, hsmul, map_add,
        map_mul]
      ring
    · rw [mul_add, map_add, map_add, map_add, hx, hy]
      ring
  · rw [add_mul, map_add, map_add, map_add, hx, hy]
    ring

private noncomputable def bialgebraCounitDerivation {S A : Type*} [CommRing S] [CommRing A]
    [Bialgebra S A] (φ : A →ₗ[S] S) (h1 : φ 1 = 0)
    (hmul : ∀ a b : A,
      φ (a * b) = φ a * Coalgebra.counit b + Coalgebra.counit a * φ b) :
    Derivation S A A where
  toLinearMap := contractRight φ ∘ₗ Coalgebra.comul (R := S) (A := A)
  map_one_eq_zero' := by
    change contractRight φ (Bialgebra.comulAlgHom S A 1) = 0
    rw [map_one, Algebra.TensorProduct.one_def, contractRight_tmul, h1, zero_smul]
  leibniz' a b := by
    change contractRight φ (Bialgebra.comulAlgHom S A (a * b)) =
      a • contractRight φ (Coalgebra.comul b) + b • contractRight φ (Coalgebra.comul a)
    rw [map_mul, contractRight_mul_of_counit_leibniz φ (Coalgebra.counit (R := S) (A := A)) hmul]
    simp only [Bialgebra.comulAlgHom_apply, contractRight_counit_comul, smul_eq_mul]

/-- The ring-general box-removal derivation $(\mathrm{id} \otimes \ell_1) \circ \Delta$ on
$\Lambda_R$. -/
noncomputable def skewingOne : Derivation R (SymmetricFunction R) (SymmetricFunction R) :=
  bialgebraCounitDerivation (linearCoordOne R) (linearCoordOne_one R) (linearCoordOne_mul R)

/-- Underlying linear map of `SymDerivation.skewingOne`. -/
theorem skewingOne_def :
    (skewingOne R).toLinearMap =
      TensorProduct.lift
          (((LinearMap.lsmul R (SymmetricFunction R)).flip).compl₂
            ((MvPolynomial.lcoeff R (Finsupp.single (0 : Fin 1) 1)).comp
              (specialization R 1).toLinearMap)) ∘ₗ
        Coalgebra.comul (R := R) (A := SymmetricFunction R) := by
  unfold skewingOne bialgebraCounitDerivation contractRight linearCoordOne
  rfl

variable {R}

private lemma skewingOne_apply_eq_contractRight (x : SymmetricFunction R) :
    skewingOne R x = contractRight (linearCoordOne R) (Coalgebra.comul (R := R) x) := by
  unfold skewingOne bialgebraCounitDerivation
  rfl

/-- Over any commutative $\mathbb{Q}$-algebra $R$, $\partial / \partial p_1$ coincides with
`skewingOne R`. -/
theorem pderivPsum_one_eq_skewingOne [Algebra ℚ R] : pderivPsum R 1 = skewingOne R := by
  refine derivation_ext_psum fun n ↦ ?_
  rw [pderivPsum_of_stablePsum, skewingOne_apply_eq_contractRight,
    SymmetricFunction.comul_of_stablePsum, map_add, contractRight_tmul, contractRight_tmul,
    linearCoordOne_one, zero_smul, zero_add]
  have hpn :
      linearCoordOne R (DirectSum.of _ (n : ℕ) (stablePsum R n.ne_zero)) =
        if n = 1 then 1 else 0 := by
    rw [linearCoordOne_apply, specialization_of, coe_stableSymmetricProj_stablePsum,
      MvPolynomial.psum, Fintype.sum_unique, Subsingleton.elim (default : Fin 1) 0, coeff_X_pow]
    have hiff : (Finsupp.single (0 : Fin 1) (n : ℕ) = Finsupp.single (0 : Fin 1) 1) ↔ n = 1 := by
      constructor
      · intro h
        have h0 := Finsupp.ext_iff.mp h 0
        simp only [Finsupp.single_eq_same] at h0
        exact Subtype.ext h0
      · rintro rfl; rfl
    exact if_congr hiff rfl rfl
  rw [hpn]
  split_ifs <;> simp

private lemma subdiagram_card_succ_iff_exists_corner {inner outer : YoungDiagram}
    (hle : inner ≤ outer) :
    outer.card = inner.card + 1 ↔ ∃ c ∈ outer.corners, inner = outer.erase c := by
  constructor
  · intro hcard
    have hsdiff : (outer.cells \ inner.cells).card = 1 := by
      rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle)]
      change outer.card - inner.card = 1
      omega
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsdiff
    have hc_mem_sdiff : c ∈ outer.cells \ inner.cells := hc_eq ▸ Finset.mem_singleton_self c
    obtain ⟨hc_out, hc_not_in⟩ := Finset.mem_sdiff.mp hc_mem_sdiff
    rw [YoungDiagram.mem_cells] at hc_out hc_not_in
    have hmem_iff (d : ℕ × ℕ) (hd : d ∈ outer) : d ∈ inner ↔ d ≠ c := by
      constructor
      · rintro hd_in rfl
        exact hc_not_in hd_in
      · intro hne
        by_contra hd_not_in
        have hd_sdiff : d ∈ outer.cells \ inner.cells :=
          Finset.mem_sdiff.mpr ⟨hd, hd_not_in⟩
        rw [hc_eq, Finset.mem_singleton] at hd_sdiff
        exact hne hd_sdiff
    have hcorner : outer.IsCorner c := by
      refine (YoungDiagram.isCorner_def outer c).mpr
        ⟨hc_out, fun hright ↦ hc_not_in ?_, fun hbelow ↦ hc_not_in ?_⟩
      · have hin : (c.1, c.2 + 1) ∈ inner :=
          (hmem_iff _ hright).mpr (fun h ↦ by cases Prod.mk.inj h; omega)
        exact inner.up_left_mem le_rfl (Nat.le_succ c.2) hin
      · have hin : (c.1 + 1, c.2) ∈ inner :=
          (hmem_iff _ hbelow).mpr (fun h ↦ by cases Prod.mk.inj h; omega)
        exact inner.up_left_mem (Nat.le_succ c.1) le_rfl hin
    refine ⟨c, YoungDiagram.mem_corners.mpr hcorner, ?_⟩
    refine SetLike.ext fun d ↦ ?_
    rw [hcorner.mem_erase_iff]
    exact ⟨fun hd ↦ ⟨hle hd, (hmem_iff d (hle hd)).mp hd⟩,
      fun ⟨hd, hne⟩ ↦ (hmem_iff d hd).mpr hne⟩
  · rintro ⟨c, hc_mem, rfl⟩
    exact ((YoungDiagram.mem_corners.mp hc_mem).card_erase).symm

private lemma linearCoordOne_of_stableSkewSchur {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    linearCoordOne R (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer)) =
      if outer.card = inner.card + 1 then 1 else 0 := by
  rw [linearCoordOne_apply, SymmetricFunction.specialization_of_stableSkewSchur,
    TauCeti.coeff_skewSchurPoly]
  split_ifs with hcard
  · obtain ⟨c, hc_mem, rfl⟩ := (subdiagram_card_succ_iff_exists_corner hle).mp hcard
    have hc : outer.IsCorner c := YoungDiagram.mem_corners.mp hc_mem
    let T₀ : BoundedSkewSSYT 1 (outer.erase c) outer :=
      ⟨{ entry := fun _ _ ↦ 0
         le := YoungDiagram.erase_le outer c
         row_weak' := fun _ _ _ ↦ le_rfl
         col_strict' := fun {i₁ i₂ j} hi hnot hmem ↦ by
           have hi₁_out : (i₁, j) ∈ outer := outer.up_left_mem hi.le le_rfl hmem
           have heq : (i₁, j) = c := by
             by_contra hne
             exact hnot (hc.mem_erase_iff.mpr ⟨hi₁_out, hne⟩)
           have hbelow : (c.1 + 1, c.2) ∈ outer := by
             rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
             exact outer.up_left_mem (Nat.succ_le_of_lt hi) le_rfl hmem
           exact absurd hbelow hc.below_notMem
         zeros_inner' := fun _ ↦ rfl
         zeros' := fun _ ↦ rfl },
       fun _ _ _ ↦ Nat.zero_lt_one⟩
    have hT₀_wt : T₀.weight = Finsupp.single (0 : Fin 1) 1 := by
      have hsum := T₀.sum_weight
      rw [Fintype.sum_unique, Subsingleton.elim (default : Fin 1) 0] at hsum
      refine Finsupp.ext fun i ↦ ?_
      rw [Subsingleton.elim i 0, Finsupp.single_eq_same, hsum]
      omega
    have huniq : Unique {T : BoundedSkewSSYT 1 (outer.erase c) outer //
        T.weight = Finsupp.single (0 : Fin 1) 1} :=
      { default := ⟨T₀, hT₀_wt⟩
        uniq := fun ⟨T, _⟩ ↦ Subtype.ext <| BoundedSkewSSYT.ext fun i j hij ↦ by
          have hlt := T.entry_lt hij
          change T.1 i j = 0
          omega }
    rw [Nat.card_unique, Nat.cast_one]
  · have hemp : IsEmpty {T : BoundedSkewSSYT 1 inner outer //
        T.weight = Finsupp.single (0 : Fin 1) 1} :=
      ⟨fun ⟨T, hwt⟩ ↦ by
        have hsum := T.sum_weight
        rw [Fintype.sum_unique, Subsingleton.elim (default : Fin 1) 0, hwt,
          Finsupp.single_eq_same] at hsum
        have hcard_le : inner.card ≤ outer.card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
        omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero]

/-- **Box-removal rule on diagram-indexed Schur functions**: over any commutative ring $R$ and for
every Young diagram $\mu$,
$$\mathrm{skewingOne}(s_\mu) = \sum_{c \in \mu.\mathrm{corners}} s_{\mu.\mathrm{erase}\, c}.$$ -/
theorem skewingOne_of_stableSchur_shapePartition (outer : YoungDiagram) :
    skewingOne R (DirectSum.of _ outer.card (stableSchur R (shapePartition outer))) =
      ∑ c ∈ outer.corners,
        DirectSum.of _ (outer.erase c).card
          (stableSchur R (shapePartition (outer.erase c))) := by
  rw [skewingOne_apply_eq_contractRight, SymmetricFunction.comul_of_stableSchur_shapePartition,
    map_sum]
  have hterm (mu : YoungDiagram) (hmu : mu ∈ outer.subdiagrams) :
      contractRight (linearCoordOne R)
          ((DirectSum.of _ mu.card (stableSchur R (shapePartition mu)) :
              SymmetricFunction R) ⊗ₜ[R]
            DirectSum.of _ (outer.card - mu.card) (stableSkewSchur R mu outer)) =
        if outer.card = mu.card + 1 then
          DirectSum.of _ mu.card (stableSchur R (shapePartition mu))
        else 0 := by
    rw [contractRight_tmul,
      linearCoordOne_of_stableSkewSchur (YoungDiagram.mem_subdiagrams.mp hmu)]
    split_ifs <;> simp
  rw [sum_congr rfl hterm, ← sum_filter]
  symm
  refine sum_bij (fun c _ ↦ outer.erase c) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro c hc
    have hcor : outer.IsCorner c := YoungDiagram.mem_corners.mp hc
    exact mem_filter.mpr
      ⟨YoungDiagram.mem_subdiagrams.mpr (YoungDiagram.erase_le outer c), hcor.card_erase.symm⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have hcor₁ : outer.IsCorner c₁ := YoungDiagram.mem_corners.mp hc₁
    have hcor₂ : outer.IsCorner c₂ := YoungDiagram.mem_corners.mp hc₂
    have hcells : outer.cells.erase c₁ = outer.cells.erase c₂ := by
      rw [← hcor₁.cells_erase, ← hcor₂.cells_erase, heq]
    by_contra hne
    have hmem : c₁ ∈ outer.cells.erase c₂ := Finset.mem_erase.mpr ⟨hne, hcor₁.mem⟩
    rw [← hcells] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  · intro mu hmu
    obtain ⟨hsub, hcard⟩ := mem_filter.mp hmu
    obtain ⟨c, hc, rfl⟩ :=
      (subdiagram_card_succ_iff_exists_corner (YoungDiagram.mem_subdiagrams.mp hsub)).mp hcard
    exact ⟨c, hc, rfl⟩

/-- **Box-removal rule for $\partial / \partial p_1$ on Schur functions**: over any commutative
$\mathbb{Q}$-algebra $R$ and for every Young diagram $\mu$,
$(\partial / \partial p_1) s_\mu = \sum_{c \in \mu.\mathrm{corners}} s_{\mu.\mathrm{erase}\, c}$. -/
theorem pderivPsum_one_of_stableSchur_shapePartition [Algebra ℚ R] (outer : YoungDiagram) :
    pderivPsum R 1 (DirectSum.of _ outer.card (stableSchur R (shapePartition outer))) =
      ∑ c ∈ outer.corners,
        DirectSum.of _ (outer.erase c).card
          (stableSchur R (shapePartition (outer.erase c))) := by
  rw [pderivPsum_one_eq_skewingOne, skewingOne_of_stableSchur_shapePartition]

end BoxRemoval

end SymDerivation
