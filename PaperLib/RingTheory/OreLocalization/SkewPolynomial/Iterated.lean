module

public import PaperLib.RingTheory.OreLocalization.SkewPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.TensorProduct.Basic

import PaperLib.RingTheory.OreLocalization.SkewPolynomial.HilbertBasis
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Iterated Skew Polynomial Subalgebras, Tensor Products, and Witnesses

This module defines iterated skew polynomial $k$-subalgebras, proves left Noetherianity of their
tensor products with left Noetherian $k$-algebras (and of the subalgebras themselves), and provides
noncommutative positive and negative witnesses for skew polynomial extensions and iterated skew
polynomial subalgebras:

- `Subalgebra.IsIteratedSkewPoly`: inductive predicate for iterated skew polynomial $k$-subalgebras
  $A \subseteq B$, closed under skew polynomial extensions with surjective twisting endomorphisms.
- `Subalgebra.IsIteratedSkewPoly.isNoetherianRing_tensorProduct` and
  `Subalgebra.IsIteratedSkewPoly.isNoetherianRing`: left Noetherianity of $A \otimes_k E$ for any
  left Noetherian $k$-algebra $E$, and of $A$ over a Noetherian commutative base ring $k$.
- Concrete positive and negative witnesses on $\mathbb{Z} \times \mathbb{Z}$, $M_2(\mathbb{Z})$,
  $k[X]$, and $\mathbb{N} \to \mathbb{Q}$ (`SkewPolynomial.exists_isEndomorphismType`,
  `SkewPolynomial.exists_isSkewPolynomialExtension`, `SkewPolynomial.exists_isDerivationType`,
  `SkewPolynomial.not_isSkewPolynomialExtension_id_zero`,
  `Subalgebra.isIteratedSkewPoly_top_polynomial`,
  `Subalgebra.not_isIteratedSkewPoly_top_pi_nat_rat`).

## Main declarations

* `Subalgebra.IsIteratedSkewPoly`, `Subalgebra.IsIteratedSkewPoly.isNoetherianRing_tensorProduct`,
  `Subalgebra.IsIteratedSkewPoly.isNoetherianRing`
* `SkewPolynomial.instMulSemiringActionProdComm`, `SkewPolynomial.exists_isEndomorphismType`,
  `SkewPolynomial.exists_isSkewPolynomialExtension`, `SkewPolynomial.exists_isDerivationType`,
  `SkewPolynomial.not_isSkewPolynomialExtension_id_zero`
* `Subalgebra.isIteratedSkewPoly_top_polynomial`,
  `Subalgebra.not_isIteratedSkewPoly_top_pi_nat_rat`
-/

@[expose] public section

section IteratedSkewPolynomialSubalgebras

open scoped TensorProduct

private lemma skewDegSubgroup_left_mul_pow_iota {R S : Type*} [Ring R] [Ring S]
    (ι : R →+* S) (σ : R →+* R) (x : S)
    (hσ : Function.Surjective σ)
    (hcomm : ∀ r : R, ∃ d : R, ι (σ r) * x = x * ι r + ι d) :
    ∀ k : ℕ, ∀ c r : R, ι c * (x ^ k * ι r) ∈ SkewPolynomial.skewDegSubgroup ι x (k + 1)
  | 0, c, r => by
    have heq : ι c * (x ^ 0 * ι r) = x ^ 0 * ι (c * r) := by simp [map_mul]
    rw [heq]
    exact SkewPolynomial.pow_mul_iota_mem_skewDegSubgroup ι x Nat.zero_lt_one (c * r)
  | k + 1, c, r => by
    obtain ⟨c₀, rfl⟩ := hσ c
    obtain ⟨d, hd⟩ := hcomm c₀
    have heq : ι (σ c₀) * (x ^ (k + 1) * ι r) =
        x * (ι c₀ * (x ^ k * ι r)) + ι d * (x ^ k * ι r) := by
      rw [pow_succ', ← mul_assoc, ← mul_assoc, hd, add_mul, add_mul, mul_assoc, mul_assoc,
        mul_assoc]
    rw [heq]
    exact AddSubgroup.add_mem _
      (SkewPolynomial.mul_mem_skewDegSubgroup_succ ι x (k + 1)
        (skewDegSubgroup_left_mul_pow_iota ι σ x hσ hcomm k c₀ r))
      (SkewPolynomial.skewDegSubgroup_mono ι x (Nat.le_succ _)
        (skewDegSubgroup_left_mul_pow_iota ι σ x hσ hcomm k d r))

private lemma skewDegSubgroup_left_mul {R S : Type*} [Ring R] [Ring S]
    (ι : R →+* S) (σ : R →+* R) (x : S)
    (hσ : Function.Surjective σ)
    (hcomm : ∀ r : R, ∃ d : R, ι (σ r) * x = x * ι r + ι d)
    (n : ℕ) (c : R) {s : S} (hs : s ∈ SkewPolynomial.skewDegSubgroup ι x n) :
    ι c * s ∈ SkewPolynomial.skewDegSubgroup ι x n := by
  refine AddSubgroup.closure_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [mul_add]; exact AddSubgroup.add_mem _ hu hv)
    (fun u _ hu ↦ by rw [mul_neg]; exact AddSubgroup.neg_mem _ hu) hs
  rintro _ ⟨k, hk, r, rfl⟩
  exact SkewPolynomial.skewDegSubgroup_mono ι x hk
    (skewDegSubgroup_left_mul_pow_iota ι σ x hσ hcomm k c r)

private def skewSpanSubring {R S : Type*} [Ring R] [Ring S]
    (ι : R →+* S) (σ : R →+* R) (x : S)
    (hσ : Function.Surjective σ)
    (hcomm : ∀ r : R, ∃ d : R, ι (σ r) * x = x * ι r + ι d) : Subring S where
  carrier := {s : S | ∃ n : ℕ, s ∈ SkewPolynomial.skewDegSubgroup ι x n}
  zero_mem' := ⟨0, AddSubgroup.zero_mem _⟩
  one_mem' := ⟨1, by
    have heq : (1 : S) = x ^ 0 * ι 1 := by simp
    rw [heq]
    exact SkewPolynomial.pow_mul_iota_mem_skewDegSubgroup ι x Nat.zero_lt_one 1⟩
  add_mem' := by
    rintro a b ⟨n₁, ha⟩ ⟨n₂, hb⟩
    exact ⟨max n₁ n₂, AddSubgroup.add_mem _
      (SkewPolynomial.skewDegSubgroup_mono ι x (le_max_left _ _) ha)
      (SkewPolynomial.skewDegSubgroup_mono ι x (le_max_right _ _) hb)⟩
  neg_mem' := by
    rintro a ⟨n, ha⟩
    exact ⟨n, AddSubgroup.neg_mem _ ha⟩
  mul_mem' := by
    rintro a b ⟨n₁, ha⟩ ⟨n₂, hb⟩
    refine ⟨n₁ + n₂, ?_⟩
    refine AddSubgroup.closure_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact AddSubgroup.add_mem _ hu hv)
      (fun u _ hu ↦ by rw [neg_mul]; exact AddSubgroup.neg_mem _ hu) ha
    rintro _ ⟨k, hk, r, rfl⟩
    have hrb : ι r * b ∈ SkewPolynomial.skewDegSubgroup ι x n₂ :=
      skewDegSubgroup_left_mul ι σ x hσ hcomm n₂ r hb
    rw [mul_assoc]
    exact SkewPolynomial.skewDegSubgroup_mono ι x (by omega)
      (SkewPolynomial.pow_mul_mem_skewDegSubgroup_add ι x k n₂ hrb)

/-- Inductive predicate characterizing **iterated skew polynomial subalgebras** $A \subseteq B$ of a
$k$-algebra $B$ over a commutative ring $k$: starting from the base $k$-subalgebra
$\bot \subseteq B$, the class is closed under skew polynomial extensions
$(A, \mathrm{incl}, x, \sigma, \delta)$ over $A_0 \le A$ with surjective ring endomorphism
$\sigma : A_0 \to A_0$ and $\sigma$-derivation $\delta : A_0 \to A_0$. -/
inductive Subalgebra.IsIteratedSkewPoly {k B : Type*} [CommRing k] [Ring B] [Algebra k B] :
    Subalgebra k B → Prop where
  /-- The base $k$-subalgebra $\bot \subseteq B$ is an iterated skew polynomial subalgebra. -/
  | bot : Subalgebra.IsIteratedSkewPoly ⊥
  /-- If $A_0 \le A$ are $k$-subalgebras of $B$ such that $A_0$ is an iterated skew polynomial
  subalgebra and $(A, \mathrm{incl}, x, \sigma, \delta)$ is a skew polynomial extension of $A_0$
  with $\sigma$ surjective, then $A$ is an iterated skew polynomial subalgebra of $B$. -/
  | step {A₀ A : Subalgebra k B} (hle : A₀ ≤ A) (hA₀ : Subalgebra.IsIteratedSkewPoly A₀)
      (x : A) (σ : A₀ →+* A₀) (hσ : Function.Surjective σ) (δ : A₀ →+ A₀)
      (hext : SkewPolynomial.IsSkewPolynomialExtension
        (Subalgebra.inclusion hle).toRingHom x σ δ) :
      Subalgebra.IsIteratedSkewPoly A

private lemma isNoetherianRing_bot_tensorProduct {k B E : Type*} [CommRing k] [Ring B] [Algebra k B]
    [Ring E] [Algebra k E] [IsNoetherianRing E] :
    IsNoetherianRing ((⊥ : Subalgebra k B) ⊗[k] E) := by
  let ψ : E →ₐ[k] (⊥ : Subalgebra k B) ⊗[k] E := Algebra.TensorProduct.includeRight
  have hsurj : Function.Surjective ψ := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a e =>
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp a.2
      have ha : a = algebraMap k (⊥ : Subalgebra k B) c := Subtype.ext hc.symm
      refine ⟨c • e, ?_⟩
      rw [ha, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rfl
    | add z₁ z₂ hz₁ hz₂ =>
      rcases hz₁ with ⟨e₁, rfl⟩
      rcases hz₂ with ⟨e₂, rfl⟩
      exact ⟨e₁ + e₂, map_add ψ e₁ e₂⟩
  exact isNoetherianRing_of_surjective E ((⊥ : Subalgebra k B) ⊗[k] E) ψ.toRingHom hsurj

private lemma isNoetherianRing_step_tensorProduct {k B E : Type*} [CommRing k] [Ring B]
    [Algebra k B] [Ring E] [Algebra k E] {A₀ : Subalgebra k B} [IsNoetherianRing (A₀ ⊗[k] E)]
    (σ : A₀ →ₐ[k] A₀) (hσ : Function.Surjective σ) (δ : A₀ →ₗ[k] A₀) (x : B)
    (hcomm : ∀ r : A₀, (σ r : B) * x = x * (r : B) + (δ r : B)) :
    IsNoetherianRing ((Algebra.adjoin k ((A₀ : Set B) ∪ {x})) ⊗[k] E) := by
  let A₁ : Subalgebra k B := Algebra.adjoin k ((A₀ : Set B) ∪ {x})
  have hle : A₀ ≤ A₁ := fun a ha ↦ Algebra.subset_adjoin (Set.mem_union_left _ ha)
  let j : A₀ →ₐ[k] A₁ := Subalgebra.inclusion hle
  let ι : A₀ ⊗[k] E →+* A₁ ⊗[k] E :=
    (Algebra.TensorProduct.map j (AlgHom.id k E)).toRingHom
  let σE : A₀ ⊗[k] E →+* A₀ ⊗[k] E :=
    (Algebra.TensorProduct.map σ (AlgHom.id k E)).toRingHom
  let δE : A₀ ⊗[k] E →ₗ[k] A₀ ⊗[k] E := LinearMap.rTensor E δ
  let x₁ : A₁ := ⟨x, Algebra.subset_adjoin (Set.mem_union_right _ rfl)⟩
  let xE : A₁ ⊗[k] E := x₁ ⊗ₜ[k] 1
  have hσE : Function.Surjective σE := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul r e =>
      obtain ⟨r₀, rfl⟩ := hσ r
      exact ⟨r₀ ⊗ₜ[k] e, by simp [σE]⟩
    | add z₁ z₂ hz₁ hz₂ =>
      rcases hz₁ with ⟨w₁, rfl⟩
      rcases hz₂ with ⟨w₂, rfl⟩
      exact ⟨w₁ + w₂, map_add σE w₁ w₂⟩
  have hcommE : ∀ z : A₀ ⊗[k] E, ∃ d : A₀ ⊗[k] E, ι (σE z) * xE = xE * ι z + ι d := fun z ↦ by
    refine ⟨δE z, ?_⟩
    induction z using TensorProduct.inductionOn with
    | tmul r e =>
      have hr : j (σ r) * x₁ = x₁ * j r + j (δ r) := Subtype.ext (hcomm r)
      calc ι (σE (r ⊗ₜ[k] e)) * xE
          = (j (σ r) * x₁) ⊗ₜ[k] (e * 1) := by simp [ι, σE, xE]
        _ = (x₁ * j r + j (δ r)) ⊗ₜ[k] e := by rw [hr, mul_one]
        _ = xE * ι (r ⊗ₜ[k] e) + ι (δE (r ⊗ₜ[k] e)) := by
            rw [TensorProduct.add_tmul]; simp [ι, xE, δE]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, add_mul, hz₁, hz₂, map_add, map_add, mul_add, map_add]
      abel
  let T : Subring (A₁ ⊗[k] E) := skewSpanSubring ι σE xE hσE hcommE
  let T_alg : Subalgebra k (A₁ ⊗[k] E) :=
    { T with
      algebraMap_mem' := fun c ↦ ⟨1, by
        have heq : algebraMap k (A₁ ⊗[k] E) c = xE ^ 0 * ι (algebraMap k (A₀ ⊗[k] E) c) := by
          simp [xE, ι, Algebra.algebraMap_eq_smul_one]
        rw [heq]
        exact SkewPolynomial.pow_mul_iota_mem_skewDegSubgroup ι xE Nat.zero_lt_one _⟩ }
  let inL : A₁ →ₐ[k] A₁ ⊗[k] E := Algebra.TensorProduct.includeLeft
  let S_B : Subalgebra k B := (T_alg.comap inL).map A₁.val
  have hA₁_le : A₁ ≤ S_B := by
    refine Algebra.adjoin_le ?_
    rintro b (hb | rfl)
    · refine ⟨⟨b, hle hb⟩, ?_, rfl⟩
      change inL ⟨b, hle hb⟩ ∈ T_alg
      refine ⟨1, ?_⟩
      have heq : inL ⟨b, hle hb⟩ = xE ^ 0 * ι (⟨b, hb⟩ ⊗ₜ[k] 1) := by
        simp [inL, xE, ι, j]
      rw [heq]
      exact SkewPolynomial.pow_mul_iota_mem_skewDegSubgroup ι xE Nat.zero_lt_one _
    · refine ⟨x₁, ?_, rfl⟩
      change inL x₁ ∈ T_alg
      refine ⟨2, ?_⟩
      have heq : inL x₁ = xE ^ 1 * ι 1 := by simp [inL, xE]
      rw [heq]
      exact SkewPolynomial.pow_mul_iota_mem_skewDegSubgroup ι xE (by decide) 1
  have hinL_mem : ∀ y : A₁, inL y ∈ T := by
    intro y
    obtain ⟨y', hy', hy'eq⟩ := hA₁_le y.2
    have hyeq : y' = y := Subtype.ext hy'eq
    rw [← hyeq]
    exact hy'
  have hT_top : ∀ s : A₁ ⊗[k] E, s ∈ T := fun s ↦ by
    induction s using TensorProduct.inductionOn with
    | tmul y e =>
      have hy : y ⊗ₜ[k] (1 : E) ∈ T := hinL_mem y
      have he : (1 : A₁) ⊗ₜ[k] e ∈ T := ⟨1, by
        have heq : (1 : A₁) ⊗ₜ[k] e = xE ^ 0 * ι (1 ⊗ₜ[k] e) := by simp [xE, ι]
        rw [heq]
        exact SkewPolynomial.pow_mul_iota_mem_skewDegSubgroup ι xE Nat.zero_lt_one _⟩
      have heq : y ⊗ₜ[k] e = (y ⊗ₜ[k] (1 : E)) * ((1 : A₁) ⊗ₜ[k] e) := by simp
      rw [heq]
      exact T.mul_mem hy he
    | add s₁ s₂ hs₁ hs₂ => exact T.add_mem hs₁ hs₂
  refine SkewPolynomial.isNoetherianRing_of_skewUnitSpan ι σE xE hσE hcommE fun s ↦ ?_
  obtain ⟨n, hn⟩ := hT_top s
  exact ⟨1, n, by simpa using hn⟩

private lemma skewExt_algebraMap_comm_and_deriv_zero {k B : Type*} [CommRing k] [Ring B]
    [Algebra k B] {A₀ A : Subalgebra k B} (hle : A₀ ≤ A) (x : A) (σ : A₀ →+* A₀) (δ : A₀ →+ A₀)
    (hext : SkewPolynomial.IsSkewPolynomialExtension
      (Subalgebra.inclusion hle).toRingHom x σ δ) (c : k) :
    σ (algebraMap k A₀ c) = algebraMap k A₀ c ∧ δ (algebraMap k A₀ c) = 0 := by
  let incl : A₀ →+* A := (Subalgebra.inclusion hle).toRingHom
  let rc : A₀ := algebraMap k A₀ c
  have hxcomm : x * incl rc = incl rc * x := by
    rw [show incl rc = algebraMap k A c from (Subalgebra.inclusion hle).commutes c]
    exact (Algebra.commutes c x).symm
  have heval : SkewPolynomial.skewMonomialEval incl x (Finsupp.single 1 rc) =
      SkewPolynomial.skewMonomialEval incl x
        (Finsupp.single 1 (σ rc) + Finsupp.single 0 (δ rc)) := by
    rw [map_add, SkewPolynomial.skewMonomialEval_single, SkewPolynomial.skewMonomialEval_single,
      SkewPolynomial.skewMonomialEval_single, pow_one, pow_zero, mul_one, ← hxcomm]
    exact hext.2.2 rc
  have hfeq := hext.2.1.1 heval
  exact ⟨by simpa using (DFunLike.congr_fun hfeq 1).symm,
    by simpa using (DFunLike.congr_fun hfeq 0).symm⟩

private lemma adjoin_eq_of_isSkewPolynomialExtension {k B : Type*} [CommRing k] [Ring B]
    [Algebra k B] {A₀ A : Subalgebra k B} (hle : A₀ ≤ A) (x : A) (σ : A₀ →+* A₀) (δ : A₀ →+ A₀)
    (hext : SkewPolynomial.IsSkewPolynomialExtension
      (Subalgebra.inclusion hle).toRingHom x σ δ) :
    Algebra.adjoin k ((A₀ : Set B) ∪ {(x : B)}) = A := by
  let S : Subalgebra k B := Algebra.adjoin k ((A₀ : Set B) ∪ {(x : B)})
  refine le_antisymm (Algebra.adjoin_le fun y hy ↦ hy.elim (hle ·) fun h ↦ h.symm ▸ x.2)
    fun b hb ↦ ?_
  obtain ⟨f, hf⟩ := hext.2.1.2 ⟨b, hb⟩
  have hval : b = ∑ m ∈ f.support, ((f m : A₀) : B) * (x : B) ^ m := by
    have h1 := congr_arg A.val hf.symm
    rw [SkewPolynomial.skewMonomialEval_apply, Finsupp.sum, map_sum] at h1
    simpa using h1
  rw [hval]
  exact S.sum_mem fun m _ ↦ S.mul_mem (Algebra.subset_adjoin (Set.mem_union_left _ (f m).2))
    (S.pow_mem (Algebra.subset_adjoin (Set.mem_union_right _ rfl)) m)

/-- If $A \subseteq B$ is an iterated skew polynomial $k$-subalgebra and $E$ is any left Noetherian
$k$-algebra, then $A \otimes_k E$ is left Noetherian (`IsNoetherianRing`). -/
theorem Subalgebra.IsIteratedSkewPoly.isNoetherianRing_tensorProduct
    {k B : Type*} [CommRing k] [Ring B] [Algebra k B]
    {A : Subalgebra k B} (hA : A.IsIteratedSkewPoly)
    (E : Type*) [Ring E] [Algebra k E] [IsNoetherianRing E] :
    IsNoetherianRing (A ⊗[k] E) := by
  induction hA with
  | bot => exact isNoetherianRing_bot_tensorProduct
  | @step A₀ A hle _ x σ hσ δ hext ih =>
    let σAlg : A₀ →ₐ[k] A₀ :=
      { σ with commutes' := fun c ↦ (skewExt_algebraMap_comm_and_deriv_zero hle x σ δ hext c).1 }
    let negδLin : A₀ →ₗ[k] A₀ :=
      { toFun := fun r ↦ -δ r
        map_add' := fun r s ↦ by rw [map_add, neg_add]
        map_smul' := fun c r ↦ by
          obtain ⟨hσc, hδc⟩ := skewExt_algebraMap_comm_and_deriv_zero hle x σ δ hext c
          rw [RingHom.id_apply, Algebra.smul_def, hext.1 (algebraMap k A₀ c) r, hσc, hδc,
            zero_mul, add_zero, Algebra.smul_def, mul_neg] }
    have hcomm : ∀ r : A₀, (σAlg r : B) * (x : B) = (x : B) * (r : B) + (negδLin r : B) :=
      fun r ↦ by
      have hr : (x : B) * (r : B) = (σ r : B) * (x : B) + (δ r : B) := by
        simpa using congr_arg A.val (hext.2.2 r)
      rw [show (σAlg r : B) = (σ r : B) from rfl, show (negδLin r : B) = -(δ r : B) from rfl, hr]
      abel
    have hnoeth : IsNoetherianRing ((Algebra.adjoin k ((A₀ : Set B) ∪ {(x : B)})) ⊗[k] E) :=
      isNoetherianRing_step_tensorProduct σAlg hσ negδLin (x : B) hcomm
    let e : (Algebra.adjoin k ((A₀ : Set B) ∪ {(x : B)})) ⊗[k] E ≃ₐ[k] A ⊗[k] E :=
      Algebra.TensorProduct.congr
        (Subalgebra.equivOfEq _ _ (adjoin_eq_of_isSkewPolynomialExtension hle x σ δ hext))
        AlgEquiv.refl
    exact isNoetherianRing_of_ringEquiv _ e.toRingEquiv

/-- Every iterated skew polynomial $k$-subalgebra $A \subseteq B$ over a Noetherian commutative
ring $k$ is left Noetherian (`IsNoetherianRing`). -/
theorem Subalgebra.IsIteratedSkewPoly.isNoetherianRing
    {k B : Type*} [CommRing k] [IsNoetherianRing k] [Ring B] [Algebra k B]
    {A : Subalgebra k B} (hA : A.IsIteratedSkewPoly) :
    IsNoetherianRing A := by
  have : IsNoetherianRing (A ⊗[k] k) := hA.isNoetherianRing_tensorProduct k
  let e : A ⊗[k] k ≃ₐ[k] A := Algebra.TensorProduct.rid k k A
  exact isNoetherianRing_of_ringEquiv (A ⊗[k] k) e.toRingEquiv

end IteratedSkewPolynomialSubalgebras

section Witnesses

namespace SkewPolynomial

/-- The `MulSemiringAction` of `Multiplicative` $\mathbb{N}$ on $\mathbb{Z} \times \mathbb{Z}$
generated by coordinate swap `RingEquiv.prodComm` via `RingHom.powersMulSemiringAction`. -/
@[instance_reducible]
def instMulSemiringActionProdComm : MulSemiringAction (Multiplicative ℕ) (ℤ × ℤ) :=
  (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom.powersMulSemiringAction

attribute [local instance] instMulSemiringActionProdComm

private lemma phi_prodComm_ne_id : (φ (R := ℤ × ℤ)) ≠ RingHom.id (ℤ × ℤ) := by
  intro hid
  have h1 := congr_arg Prod.fst (DFunLike.congr_fun hid (1, 0))
  exact zero_ne_one h1

private lemma X_mul_cRingHom_prodComm_ne :
    (X : SkewPolynomial (ℤ × ℤ)) * CRingHom (1, 0) ≠
      CRingHom (1, 0) * (X : SkewPolynomial (ℤ × ℤ)) := by
  intro hc
  rw [X_mul_cRingHom, CRingHom_eq_C, CRingHom_eq_C, C_mul_X_eq_monomial,
    C_mul_X_eq_monomial] at hc
  have h1 := congr_arg Prod.fst (congr_arg (fun p : SkewPolynomial (ℤ × ℤ) ↦ p.coeff 1) hc)
  simp only [coeff_monomial, ite_true] at h1
  exact zero_ne_one h1

/-- Positive noncommutative witness for
`SkewPolynomial.IsSkewPolynomialExtension.IsEndomorphismType` on $\mathbb{Z} \times \mathbb{Z}$
under coordinate swap, with $\sigma \neq \mathrm{id}$ and $X C(1, 0) \neq C(1, 0) X$. -/
theorem exists_isEndomorphismType :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (A : Type) (_ : Ring A)
      (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R)
      (_ : σ ≠ RingHom.id R) (_ : ∃ r : R, x * ι r ≠ ι r * x),
      IsSkewPolynomialExtension.IsEndomorphismType ι x σ δ :=
  ⟨ℤ × ℤ, inferInstance, inferInstance, SkewPolynomial (ℤ × ℤ), inferInstance,
    CRingHom, X, φ, 0, phi_prodComm_ne_id, ⟨(1, 0), X_mul_cRingHom_prodComm_ne⟩,
    isEndomorphismType_cRingHom_X⟩

/-- Positive noncommutative witness for `SkewPolynomial.IsSkewPolynomialExtension` on
$\mathbb{Z} \times \mathbb{Z}$ under coordinate swap, with $\sigma \neq \mathrm{id}$ and
$X C(1, 0) \neq C(1, 0) X$. -/
theorem exists_isSkewPolynomialExtension :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (A : Type) (_ : Ring A)
      (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R)
      (_ : σ ≠ RingHom.id R) (_ : ∃ r : R, x * ι r ≠ ι r * x),
      IsSkewPolynomialExtension ι x σ δ :=
  ⟨ℤ × ℤ, inferInstance, inferInstance, SkewPolynomial (ℤ × ℤ), inferInstance,
    CRingHom, X, φ, 0, phi_prodComm_ne_id, ⟨(1, 0), X_mul_cRingHom_prodComm_ne⟩,
    isSkewPolynomialExtension_cRingHom_X⟩

/-- Positive noncommutative witness for `SkewPolynomial.IsSkewPolynomialExtension.IsDerivationType`
over $M_2(\mathbb{Z})$ with shifted generator $X + C(E_{01})$ and nonzero inner derivation
$\delta(r) = E_{01} r - r E_{01} \neq 0$. -/
theorem exists_isDerivationType :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (A : Type) (_ : Ring A)
      (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R)
      (_ : δ ≠ 0) (_ : ∃ r : R, x * ι r ≠ ι r * x),
      IsSkewPolynomialExtension.IsDerivationType ι x σ δ := by
  let _ : MulSemiringAction (Multiplicative ℕ) (Matrix (Fin 2) (Fin 2) ℤ) :=
    (RingHom.id (Matrix (Fin 2) (Fin 2) ℤ)).powersMulSemiringAction
  let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let b : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  have hφ : (φ (R := Matrix (Fin 2) (Fin 2) ℤ)) = RingHom.id _ := by ext m i j; rfl
  have hba : a * b - b * a ≠ 0 := by
    intro h0
    have h01 : (a * b - b * a) 0 1 = 0 := by rw [h0]; rfl
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at h01
    have hval : a 0 0 * b 0 1 + a 0 1 * b 1 1 - (b 0 0 * a 0 1 + b 0 1 * a 1 1) = 1 := by
      simp [a, b]
    rw [hval] at h01
    exact one_ne_zero h01
  have hδ : adSkewDerivation (φ (R := Matrix (Fin 2) (Fin 2) ℤ)) a ≠ 0 :=
    (adSkewDerivation_ne_zero_iff_of_eq_id a hφ).mpr ⟨b, sub_ne_zero.mp hba⟩
  have hcomm : (X + C a : SkewPolynomial (Matrix (Fin 2) (Fin 2) ℤ)) * CRingHom b ≠
      CRingHom b * (X + C a : SkewPolynomial (Matrix (Fin 2) (Fin 2) ℤ)) := by
    intro hc
    have hext := (isSkewPolynomialExtension_cRingHom_X_add_C a).2.2 b
    rw [hφ, RingHom.id_apply, hc] at hext
    have hC0 : (CRingHom (adSkewDerivation (φ (R := Matrix (Fin 2) (Fin 2) ℤ)) a b) :
        SkewPolynomial (Matrix (Fin 2) (Fin 2) ℤ)) = 0 := left_eq_add.mp hext
    have h0 : adSkewDerivation (φ (R := Matrix (Fin 2) (Fin 2) ℤ)) a b = 0 := by
      have hc0 := congr_arg (fun p : SkewPolynomial (Matrix (Fin 2) (Fin 2) ℤ) ↦ p.coeff 0) hC0
      simpa [CRingHom_eq_C] using hc0
    rw [adSkewDerivation_apply, hφ, RingHom.id_apply] at h0
    exact hba h0
  exact ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance,
    SkewPolynomial (Matrix (Fin 2) (Fin 2) ℤ), inferInstance,
    CRingHom, X + C a, φ, adSkewDerivation φ a, hδ, ⟨b, hcomm⟩,
    isDerivationType_cRingHom_X_add_C a hφ⟩

/-- Evaluating at $0 \in \mathbb{Z}$ fails to give a skew polynomial extension on $\mathbb{Z}$
because `SkewPolynomial.skewMonomialEval` is not injective. -/
theorem not_isSkewPolynomialExtension_id_zero :
    ¬ IsSkewPolynomialExtension (RingHom.id ℤ) (0 : ℤ) (RingHom.id ℤ) (0 : ℤ →+ ℤ) := by
  intro h
  have hinj := h.2.1.1
  have h1 : skewMonomialEval (RingHom.id ℤ) (0 : ℤ) (Finsupp.single 1 1) =
      skewMonomialEval (RingHom.id ℤ) (0 : ℤ) 0 := by simp
  have h2 : (Finsupp.single 1 (1 : ℤ) : ℕ →₀ ℤ) 1 = (0 : ℕ →₀ ℤ) 1 :=
    congrFun (congrArg DFunLike.coe (hinj h1)) 1
  simp at h2

/-- Negative non-tautology witness for `SkewPolynomial.IsSkewPolynomialExtension` on a nontrivial
ring. -/
example : ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (A : Type) (_ : Ring A)
    (ι : R →+* A) (x : A) (σ : R →+* R) (δ : R →+ R),
    ¬ IsSkewPolynomialExtension ι x σ δ :=
  ⟨ℤ, inferInstance, inferInstance, ℤ, inferInstance, RingHom.id ℤ, 0, RingHom.id ℤ, 0,
    not_isSkewPolynomialExtension_id_zero⟩

end SkewPolynomial

/-- The polynomial algebra $k[X]$ (`⊤ : Subalgebra k (Polynomial k)`) over any commutative ring $k$
is an iterated skew polynomial $k$-subalgebra (`Subalgebra.IsIteratedSkewPoly`). -/
theorem Subalgebra.isIteratedSkewPoly_top_polynomial (k : Type*) [CommRing k] :
    (⊤ : Subalgebra k (Polynomial k)).IsIteratedSkewPoly := by
  let A₀ : Subalgebra k (Polynomial k) := ⊥
  let hle : A₀ ≤ (⊤ : Subalgebra k (Polynomial k)) := bot_le
  let incl : A₀ →+* (⊤ : Subalgebra k (Polynomial k)) := (Subalgebra.inclusion hle).toRingHom
  let x : (⊤ : Subalgebra k (Polynomial k)) := ⟨Polynomial.X, trivial⟩
  have hbot_eq : ∀ r : A₀, (r : Polynomial k) = Polynomial.C (r.1.coeff 0) := fun r ↦ by
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp r.2
    rw [Polynomial.algebraMap_eq] at hc
    rw [← hc, Polynomial.coeff_C_zero]
  have heval_coeff : ∀ (f : ℕ →₀ A₀) (n : ℕ),
      (SkewPolynomial.skewMonomialEval incl x f).1.coeff n = (f n).1.coeff 0 := fun f n ↦ by
    have hval : (SkewPolynomial.skewMonomialEval incl x f).1 =
        ∑ m ∈ f.support, Polynomial.monomial m ((f m).1.coeff 0) := by
      have h1 : (SkewPolynomial.skewMonomialEval incl x f).1 =
          ∑ m ∈ f.support, (f m : Polynomial k) * Polynomial.X ^ m := by
        rw [SkewPolynomial.skewMonomialEval_apply, Finsupp.sum]
        simp [x, incl]
      rw [h1]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      conv_lhs => rw [hbot_eq (f m), Polynomial.C_mul_X_pow_eq_monomial]
    rw [hval, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    by_cases hn : n ∈ f.support
    · rw [Finset.sum_eq_single n (fun m _ hmn ↦ ite_eq_right hmn) (fun hnot ↦ absurd hn hnot),
        ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun hmn : m = n ↦ hn (hmn ▸ hm)]
      have hf0 : f n = 0 := not_ne_iff.mp fun hne ↦ hn (Finsupp.mem_support_iff.mpr hne)
      simp [hf0]
  refine Subalgebra.IsIteratedSkewPoly.step hle Subalgebra.IsIteratedSkewPoly.bot x
    (RingHom.id A₀) Function.surjective_id 0
    ⟨SkewPolynomial.IsSkewDerivation.zero _, ⟨?_, ?_⟩, fun r ↦ by simp [mul_comm]⟩
  · refine fun f g hfg ↦ Finsupp.ext fun n ↦ Subtype.ext ?_
    rw [hbot_eq (f n), hbot_eq (g n), ← heval_coeff f n, hfg, heval_coeff g n]
  · intro p
    let f : ℕ →₀ A₀ := Finsupp.onFinset p.1.support (fun n ↦ algebraMap k A₀ (p.1.coeff n))
      (fun n hn ↦ Polynomial.mem_support_iff.mpr fun h0 ↦ hn (by rw [h0, map_zero]))
    refine ⟨f, Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_))⟩
    rw [heval_coeff f n]
    change (algebraMap k (Polynomial k) (p.1.coeff n)).coeff 0 = p.1.coeff n
    rw [Polynomial.algebraMap_eq, Polynomial.coeff_C_zero]

/-- The full infinite product algebra $\mathbb{N} \to \mathbb{Q}$ over $\mathbb{Q}$ is not an
iterated skew polynomial $\mathbb{Q}$-subalgebra (`Subalgebra.IsIteratedSkewPoly`). -/
theorem Subalgebra.not_isIteratedSkewPoly_top_pi_nat_rat :
    ¬ (⊤ : Subalgebra ℚ (ℕ → ℚ)).IsIteratedSkewPoly := by
  intro h
  have hnoethTop : IsNoetherianRing (⊤ : Subalgebra ℚ (ℕ → ℚ)) := h.isNoetherianRing
  have hnoeth : IsNoetherianRing (ℕ → ℚ) :=
    isNoetherianRing_of_ringEquiv (⊤ : Subalgebra ℚ (ℕ → ℚ)) Subalgebra.topEquiv.toRingEquiv
  let chain : ℕ →o Ideal (ℕ → ℚ) :=
    { toFun := fun n ↦
        { carrier := {f : ℕ → ℚ | ∀ k ≥ n, f k = 0}
          zero_mem' := fun _ _ ↦ rfl
          add_mem' := fun {a b} ha hb k hk ↦ by simp [ha k hk, hb k hk]
          smul_mem' := fun c {a} ha k hk ↦ by simp [ha k hk] }
      monotone' := fun m n hmn f hf k hk ↦ hf k (le_trans hmn hk) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherianRing_iff.mp hnoeth) chain
  let e : ℕ → ℚ := fun k ↦ if k = n then 1 else 0
  have he : e ∈ chain (n + 1) := fun k hk ↦ ite_eq_right (by omega)
  have he' : e ∈ chain n := (hn (n + 1) (Nat.le_succ n)) ▸ he
  have h0 : e n = 0 := he' n le_rfl
  simp [e] at h0

/-- Positive non-vacuity witness for `Subalgebra.IsIteratedSkewPoly` on a nontrivial algebra. -/
example : ∃ (k B : Type) (_ : CommRing k) (_ : Ring B) (_ : Nontrivial B) (_ : Algebra k B)
    (A : Subalgebra k B), A.IsIteratedSkewPoly :=
  ⟨ℤ, Polynomial ℤ, inferInstance, inferInstance, inferInstance, inferInstance, ⊤,
    Subalgebra.isIteratedSkewPoly_top_polynomial ℤ⟩

/-- Negative non-tautology witness for `Subalgebra.IsIteratedSkewPoly` on a nontrivial algebra. -/
example : ∃ (k B : Type) (_ : CommRing k) (_ : Ring B) (_ : Nontrivial B) (_ : Algebra k B)
    (A : Subalgebra k B), ¬ A.IsIteratedSkewPoly :=
  ⟨ℚ, ℕ → ℚ, inferInstance, inferInstance, inferInstance, inferInstance, ⊤,
    Subalgebra.not_isIteratedSkewPoly_top_pi_nat_rat⟩

end Witnesses
