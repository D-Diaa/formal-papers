module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.DeformedVerma
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Deformed Tensor Products, Exact Bézout Idempotents, and Central Polynomial Action

This module provides the ring-theoretic and module-theoretic building blocks for deformed
projective modules over an arbitrary commutative `K`-algebra `A`:

1. **Exact polynomial Bézout idempotents** (`splitLinearProd`,
   `exists_bezout_poly_of_isUnit_sub`, `exists_eval_ne_of_finset_ne`):
   constructs universal Bézout relations `U * P + V * Q = 1` in `A[X]` whenever all root
   differences between `P` and `Q` are units in `A`.
2. **Central polynomial action and filtration-idempotent splitting** (`evalCenterAlg`,
   `evalCenterAlg_commutes`, `evalCenterAlg_smul_deformedVerma`,
   `evalCenterAlg_splitLinearProd_annihilates`, `filtrationIdempotentUniqueStepEquiv`):
   evaluates polynomials in `A[X]` at `1 ⊗ₜ z ∈ Z(A ⊗[K] U(L))`, proving centrality, base-change
   compatibility, annihilation of filtered modules, and that an idempotent preserving a filtration
   and acting by `1` on a single step `k₀` and `0` on all others yields an isomorphism from its
   range onto the `k₀`-th subquotient.
3. **Diagonal `(A ⊗[K] U(L))`-module structure on `DeformedTensor K M E`**
   (`DeformedTensor`, `DeformedTensor.mapLeft`, `DeformedTensor.evalCounit`,
   `DeformedTensor.dualHomEquiv`, `DeformedTensor.assocEquiv`):
   wraps `M ⊗[K] E` in a 1-field structure (avoiding any typeclass diamond with Mathlib's
   `TensorProduct.leftModule`), equips it with the diagonal `(A ⊗[K] U(L))`-action, and proves
   the tensor–dual hom adjunction and associativity equivalence.
-/

@[expose] public section

open scoped TensorProduct

open LieAlgebra Module TauCeti TauCeti.UniversalEnvelopingAlgebra

namespace LieModule

universe u v

/-! ### 1. Exact Polynomial Bézout Idempotents over Commutative Rings -/

section BezoutIdempotent

/-- Product of linear factors `∏ i ∈ s, (X - C (c i))` in `A[X]`. -/
noncomputable def splitLinearProd {A : Type*} [CommRing A] {ι : Type*}
    (s : Finset ι) (c : ι → A) : Polynomial A :=
  ∏ i ∈ s, (Polynomial.X - Polynomial.C (c i))

/-- **Exact Bézout identity for unit-separated split polynomials**: if `c i - d j` is a unit in `A`
for all `i ∈ s` and `j ∈ t`, then
`∃ U V : A[X], U * splitLinearProd s c + V * splitLinearProd t d = 1`. -/
theorem exists_bezout_poly_of_isUnit_sub {A : Type*} [CommRing A] {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (c : ι → A) (d : κ → A)
    (hunit : ∀ i ∈ s, ∀ j ∈ t, IsUnit (c i - d j)) :
    ∃ U V : Polynomial A,
      U * splitLinearProd s c + V * splitLinearProd t d = 1 := by
  classical
  have hsingle : ∀ (t : Finset κ) (a : A), (∀ j ∈ t, IsUnit (a - d j)) →
      ∃ U V : Polynomial A,
        U * (Polynomial.X - Polynomial.C a) + V * splitLinearProd t d = 1 := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro a _; exact ⟨0, 1, by simp [splitLinearProd]⟩
    | @insert j t' hj ih =>
      intro a ha
      obtain ⟨U₁, V₁, h1⟩ := ih a (fun k hk ↦ ha k (Finset.mem_insert_of_mem hk))
      obtain ⟨u, hu⟩ := ha j (Finset.mem_insert_self j t')
      let invA : A := (u⁻¹ : Aˣ)
      have hinv : invA * (a - d j) = 1 := by
        change (u⁻¹ : Aˣ) * (a - d j) = 1
        rw [← hu]; exact Units.inv_mul u
      have h2 : Polynomial.C (-invA) * (Polynomial.X - Polynomial.C a) +
          Polynomial.C invA * (Polynomial.X - Polynomial.C (d j)) = 1 := by
        calc Polynomial.C (-invA) * (Polynomial.X - Polynomial.C a) +
              Polynomial.C invA * (Polynomial.X - Polynomial.C (d j))
            = Polynomial.C invA * Polynomial.C (a - d j) := by
              simp only [map_neg, map_sub]; ring
          _ = Polynomial.C (invA * (a - d j)) := (map_mul Polynomial.C _ _).symm
          _ = 1 := by rw [hinv, map_one]
      let P := Polynomial.X - Polynomial.C a
      let Q₁ := splitLinearProd t' d
      let Q₂ := Polynomial.X - Polynomial.C (d j)
      refine ⟨U₁ + V₁ * Q₁ * Polynomial.C (-invA), V₁ * Polynomial.C invA, ?_⟩
      change (U₁ + V₁ * Q₁ * Polynomial.C (-invA)) * P +
        (V₁ * Polynomial.C invA) * splitLinearProd (insert j t') d = 1
      have hprod : splitLinearProd (insert j t') d = Q₂ * Q₁ := by
        simp only [splitLinearProd, Finset.prod_insert hj, Q₁, Q₂]
      rw [hprod]
      calc (U₁ + V₁ * Q₁ * Polynomial.C (-invA)) * P + (V₁ * Polynomial.C invA) * (Q₂ * Q₁)
          = U₁ * P + V₁ * Q₁ * (Polynomial.C (-invA) * P + Polynomial.C invA * Q₂) := by ring
        _ = U₁ * P + V₁ * Q₁ * 1 := by rw [h2]
        _ = 1 := by rw [mul_one]; exact h1
  revert hunit
  induction s using Finset.induction with
  | empty =>
    intro _; exact ⟨1, 0, by simp [splitLinearProd]⟩
  | @insert i s' hi ih =>
    intro hunit
    obtain ⟨U₁, V₁, h1⟩ := ih (fun k hk j hj ↦ hunit k (Finset.mem_insert_of_mem hk) j hj)
    obtain ⟨U₂, V₂, h2⟩ := hsingle t (c i) (fun j hj ↦ hunit i (Finset.mem_insert_self i s') j hj)
    let P₁ := splitLinearProd s' c
    let P₂ := Polynomial.X - Polynomial.C (c i)
    let Q := splitLinearProd t d
    refine ⟨U₁ * U₂, V₁ + U₁ * P₁ * V₂, ?_⟩
    change (U₁ * U₂) * splitLinearProd (insert i s') c + (V₁ + U₁ * P₁ * V₂) * Q = 1
    have hprod : splitLinearProd (insert i s') c = P₂ * P₁ := by
      simp only [splitLinearProd, Finset.prod_insert hi, P₁, P₂]
    rw [hprod]
    calc (U₁ * U₂) * (P₂ * P₁) + (V₁ + U₁ * P₁ * V₂) * Q
        = U₁ * P₁ * (U₂ * P₂ + V₂ * Q) + V₁ * Q := by ring
      _ = U₁ * P₁ * 1 + V₁ * Q := by rw [h2]
      _ = 1 := by rw [mul_one]; exact h1

/-- Over a characteristic-zero field `K`, given a target `K`-linear functional `χ₀` and finitely
many distinct `K`-linear functionals `χ_j ≠ χ₀` on `V`, there exists a single `z ∈ V` separating
`χ₀` from all `χ_j`. -/
theorem exists_eval_ne_of_finset_ne {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {ι : Type*} (s : Finset ι)
    (χ₀ : V →ₗ[K] K) (χ : ι → V →ₗ[K] K) (hne : ∀ j ∈ s, χ j ≠ χ₀) :
    ∃ z : V, ∀ j ∈ s, χ j z ≠ χ₀ z := by
  classical
  have hker (j : ι) (hj : j ∈ s) : LinearMap.ker (χ j - χ₀) ≠ ⊤ := by
    intro htop
    apply hne j hj
    ext v
    have hv : v ∈ LinearMap.ker (χ j - χ₀) := htop ▸ Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  have haux : ∀ (t : Finset ι), (∀ j ∈ t, LinearMap.ker (χ j - χ₀) ≠ ⊤) →
      ∃ z : V, ∀ j ∈ t, z ∉ LinearMap.ker (χ j - χ₀) := by
    intro t
    induction t using Finset.induction with
    | empty => intro _; exact ⟨0, by simp⟩
    | @insert j t' hj ih =>
      intro ht
      obtain ⟨z₁, hz₁⟩ := ih (fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
      by_cases hjz : z₁ ∉ LinearMap.ker (χ j - χ₀)
      · exact ⟨z₁, fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hjz
          · exact hz₁ k hk'⟩
      · push Not at hjz
        have htop_ne : LinearMap.ker (χ j - χ₀) ≠ ⊤ := ht j (Finset.mem_insert_self j t')
        obtain ⟨z₂, hz₂⟩ : ∃ z₂ : V, z₂ ∉ LinearMap.ker (χ j - χ₀) := by
          by_contra hall; push Not at hall
          exact htop_ne (eq_top_iff.mpr fun v _ ↦ hall v)
        let bad (k : ι) : Set K := {a : K | z₁ + a • z₂ ∈ LinearMap.ker (χ k - χ₀)}
        have hbad_sub (k : ι) (hk : k ∈ t') : (bad k).Subsingleton := by
          intro a₁ ha₁ a₂ ha₂
          have ha₁' : z₁ + a₁ • z₂ ∈ LinearMap.ker (χ k - χ₀) := ha₁
          have ha₂' : z₁ + a₂ • z₂ ∈ LinearMap.ker (χ k - χ₀) := ha₂
          have hsub : (a₁ - a₂) • z₂ ∈ LinearMap.ker (χ k - χ₀) := by
            have h1 := Submodule.sub_mem _ ha₁' ha₂'
            rwa [show (z₁ + a₁ • z₂) - (z₁ + a₂ • z₂) = (a₁ - a₂) • z₂ by
              rw [sub_smul]; abel] at h1
          by_contra hne_a
          have hz2_mem : z₂ ∈ LinearMap.ker (χ k - χ₀) := by
            have h2 := Submodule.smul_mem _ (a₁ - a₂)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_a), one_smul] at h2
          have hz1_mem : z₁ ∈ LinearMap.ker (χ k - χ₀) := by
            have h3 := Submodule.sub_mem _ ha₁' (Submodule.smul_mem _ a₁ hz2_mem)
            rwa [add_sub_cancel_right] at h3
          exact hz₁ k hk hz1_mem
        have hfin : (⋃ k ∈ t', bad k).Finite :=
          t'.finite_toSet.biUnion fun k hk ↦ (hbad_sub k hk).finite
        have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
        obtain ⟨a, _, ha_not⟩ := (hinf.sdiff (hfin.union (Set.finite_singleton (0 : K)))).nonempty
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, not_or,
          not_exists] at ha_not
        refine ⟨z₁ + a • z₂, fun k hk ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · intro hmem
          have h2 := Submodule.sub_mem _ hmem hjz
          rw [add_sub_cancel_left] at h2
          have h3 := Submodule.smul_mem _ a⁻¹ h2
          rw [smul_smul, inv_mul_cancel₀ ha_not.2, one_smul] at h3
          exact hz₂ h3
        · exact ha_not.1 k hk'
  obtain ⟨z, hz⟩ := haux s hker
  exact ⟨z, fun j hj hEq ↦ hz j hj (LinearMap.mem_ker.mpr (sub_eq_zero.mpr hEq))⟩

end BezoutIdempotent

/-! ### 2. Central Polynomial Evaluation and Filtration-Idempotent Splitting -/

section CentralPolynomial

variable {K : Type} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

local notation "U" => _root_.UniversalEnvelopingAlgebra K L

/-- Evaluation `A[X] →ₐ[A] (A ⊗[K] U(L))` sending `X ↦ 1 ⊗ₜ z` for a central element
`z ∈ Z(U(L))`. -/
noncomputable def evalCenterAlg (A : Type u) [CommRing A] [Algebra K A]
    (z : Subalgebra.center K U) : Polynomial A →ₐ[A] (A ⊗[K] U) :=
  Polynomial.aeval ((1 : A) ⊗ₜ[K] (z : U))

@[simp]
theorem evalCenterAlg_C {A : Type u} [CommRing A] [Algebra K A]
    (z : Subalgebra.center K U) (a : A) :
    evalCenterAlg A z (Polynomial.C a) = a ⊗ₜ[K] (1 : U) := by
  rw [evalCenterAlg, Polynomial.aeval_C]; rfl

@[simp]
theorem evalCenterAlg_X {A : Type u} [CommRing A] [Algebra K A]
    (z : Subalgebra.center K U) :
    evalCenterAlg A z Polynomial.X = (1 : A) ⊗ₜ[K] (z : U) := by
  rw [evalCenterAlg, Polynomial.aeval_X]

/-- Every element in the image of `evalCenterAlg A z` lies in the center of `A ⊗[K] U(L)`. -/
theorem evalCenterAlg_commutes {A : Type u} [CommRing A] [Algebra K A]
    (z : Subalgebra.center K U) (p : Polynomial A) (r : A ⊗[K] U) :
    evalCenterAlg A z p * r = r * evalCenterAlg A z p := by
  have hz : ∀ s : A ⊗[K] U, ((1 : A) ⊗ₜ[K] (z : U)) * s = s * ((1 : A) ⊗ₜ[K] (z : U)) := fun s ↦ by
    induction s using TensorProduct.inductionOn with
    | add s₁ s₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
    | tmul a u =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, (Subalgebra.mem_center_iff.mp z.2 u).symm]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalCenterAlg_C, evalCenterAlg_X]
    have ha : (a ⊗ₜ[K] (1 : U)) * r = r * (a ⊗ₜ[K] (1 : U)) := by
      have h1 : (a ⊗ₜ[K] (1 : U)) = algebraMap A (A ⊗[K] U) a := rfl
      rw [h1, Algebra.commutes]
    have hpow : ∀ k : ℕ, ((1 : A) ⊗ₜ[K] (z : U)) ^ k * r = r * ((1 : A) ⊗ₜ[K] (z : U)) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, hz, ← mul_assoc, ih, mul_assoc]
    rw [mul_assoc, hpow n, ← mul_assoc, ha, mul_assoc]

/-- Base-change compatibility of `evalCenterAlg`: along any `K`-algebra hom `ψ : A →ₐ[K] C`,
`(ψ ⊗ id)(evalCenterAlg A z p) = evalCenterAlg C z (p.map ψ)`. -/
theorem evalCenterAlg_map {A : Type u} {C : Type*} [CommRing A] [Algebra K A]
    [CommRing C] [Algebra K C] (ψ : A →ₐ[K] C) (z : Subalgebra.center K U) (p : Polynomial A) :
    Algebra.TensorProduct.map ψ (AlgHom.id K U) (evalCenterAlg A z p) =
      evalCenterAlg C z (p.map ψ) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [Polynomial.map_add, map_add, map_add, map_add, h₁, h₂]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_mul, map_pow, map_pow, map_mul, map_pow,
      evalCenterAlg_C, evalCenterAlg_C, evalCenterAlg_X, evalCenterAlg_X,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    rfl

/-- Multiplication by `evalCenterAlg A z p` as an `(A ⊗[K] U(L))`-linear endomorphism of any
`(A ⊗[K] U(L))`-module `M`. -/
noncomputable def evalCenterEnd {A : Type u} [CommRing A] [Algebra K A]
    (M : Type*) [AddCommGroup M] [Module (A ⊗[K] U) M]
    (z : Subalgebra.center K U) (p : Polynomial A) :
    Module.End (A ⊗[K] U) M where
  toFun m := evalCenterAlg A z p • m
  map_add' m₁ m₂ := smul_add _ m₁ m₂
  map_smul' r m := by
    change evalCenterAlg A z p • (r • m) = r • (evalCenterAlg A z p • m)
    rw [smul_smul, smul_smul, evalCenterAlg_commutes]

@[simp]
theorem evalCenterEnd_apply {A : Type u} [CommRing A] [Algebra K A]
    {M : Type*} [AddCommGroup M] [Module (A ⊗[K] U) M]
    (z : Subalgebra.center K U) (p : Polynomial A) (m : M) :
    evalCenterEnd M z p m = evalCenterAlg A z p • m := rfl

theorem evalCenterEnd_mul {A : Type u} [CommRing A] [Algebra K A]
    {M : Type*} [AddCommGroup M] [Module (A ⊗[K] U) M]
    (z : Subalgebra.center K U) (p q : Polynomial A) :
    evalCenterEnd M z (p * q) = (evalCenterEnd M z p).comp (evalCenterEnd M z q) := by
  ext m
  change evalCenterAlg A z (p * q) • m = evalCenterAlg A z p • (evalCenterAlg A z q • m)
  rw [map_mul, mul_smul]

theorem evalCenterEnd_one {A : Type u} [CommRing A] [Algebra K A]
    {M : Type*} [AddCommGroup M] [Module (A ⊗[K] U) M]
    (z : Subalgebra.center K U) :
    evalCenterEnd M z 1 = (LinearMap.id : Module.End (A ⊗[K] U) M) := by
  ext m
  change evalCenterAlg A z 1 • m = m
  rw [map_one, one_smul]

/-- Action of `evalCenterAlg A z p` on a deformed Verma module `DeformedVerma b A μ`. -/
theorem evalCenterAlg_smul_deformedVerma [CharZero K] [IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (b : (IsKilling.rootSystem H).Base)
    (A : Type u) [CommRing A] [Algebra K A] (μ : H →ₗ[K] A)
    (z : Subalgebra.center K U) (p : Polynomial A) (m : DeformedVerma b A μ) :
    evalCenterAlg A z p • m = p.eval (deformedCentralCharacter b A μ z) • m := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, Polynomial.eval_add, add_smul, add_smul, h₁, h₂]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalCenterAlg_C, evalCenterAlg_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_smul,
      mul_smul]
    have hpow : ∀ k : ℕ, ((1 : A) ⊗ₜ[K] (z : U)) ^ k • m =
        (deformedCentralCharacter b A μ z) ^ k • m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, mul_smul, mul_smul, center_smul_deformedVerma, smul_comm, ih,
          smul_comm]
    rw [hpow n]
    have ha : (a ⊗ₜ[K] (1 : U)) • ((deformedCentralCharacter b A μ z) ^ n • m) =
        a • ((deformedCentralCharacter b A μ z) ^ n • m) := by
      rw [← algebraMap_smul (A ⊗[K] U) a]; rfl
    rw [ha]

/-- If `0 = F 0 ≤ F 1 ≤ ⋯ ≤ F r = ⊤` is an `(A ⊗[K] U(L))`-submodule filtration of `M` such that
`(1 ⊗ₜ z - c k ⊗ₜ 1)` maps `F (k + 1)` into `F k` for each `k : Fin r`, then
`evalCenterAlg A z (splitLinearProd Finset.univ c)` annihilates `M`. -/
theorem evalCenterAlg_splitLinearProd_annihilates {A : Type u} [CommRing A] [Algebra K A]
    {M : Type*} [AddCommGroup M] [Module (A ⊗[K] U) M]
    {r : ℕ} (F : Fin (r + 1) → Submodule (A ⊗[K] U) M)
    (hF0 : F 0 = ⊥) (hFr : F (Fin.last r) = ⊤)
    (z : Subalgebra.center K U) (c : Fin r → A)
    (hstep : ∀ k : Fin r, ∀ x ∈ F k.succ,
      evalCenterAlg A z (Polynomial.X - Polynomial.C (c k)) • x ∈ F k.castSucc) :
    ∀ x : M, evalCenterAlg A z (splitLinearProd Finset.univ c) • x = 0 := by
  classical
  have hind : ∀ (n : ℕ) (hn : n ≤ r) (x : M), x ∈ F ⟨n, Nat.lt_succ_of_le hn⟩ →
      evalCenterAlg A z (∏ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.1 < n),
        (Polynomial.X - Polynomial.C (c k))) • x = 0 := by
    intro n
    induction n with
    | zero =>
      intro hn x hx
      have h0 : x = 0 := (Submodule.mem_bot _).mp (hF0 ▸ hx)
      rw [h0, smul_zero]
    | succ n ih =>
      intro hn x hx
      let k₀ : Fin r := ⟨n, hn⟩
      have hfilt : Finset.univ.filter (fun k : Fin r ↦ k.1 < n + 1) =
          insert k₀ (Finset.univ.filter (fun k : Fin r ↦ k.1 < n)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k₀]
        omega
      have hnot : k₀ ∉ Finset.univ.filter (fun k : Fin r ↦ k.1 < n) := by
        simp [k₀]
      rw [hfilt, Finset.prod_insert hnot, mul_comm, map_mul, mul_smul]
      exact ih (Nat.le_of_succ_le hn) _ (hstep k₀ x hx)
  intro x
  have hfull : Finset.univ.filter (fun k : Fin r ↦ k.1 < r) = Finset.univ := by
    ext k; simp
  have hx : x ∈ F ⟨r, Nat.lt_succ_self r⟩ := by
    rw [show (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r from rfl, hFr]
    exact Submodule.mem_top
  have h0 := hind r le_rfl x hx
  rwa [splitLinearProd, ← hfull]

/-- **Filtration–idempotent unique-step isomorphism**: if an `R`-linear idempotent `e : End R M`
preserves a finite filtration `0 = F 0 ≤ ⋯ ≤ F r = ⊤`, acts as `0` on `F (j+1) / F j` for all
`j ≠ k₀`, and acts as `id` on `F (k₀+1) / F k₀`, then `LinearMap.range e` is isomorphic to the
`k₀`-th subquotient `F (k₀+1) ⧸ comap subtype (F k₀)`, via `⟨e x, _⟩ ↦ ⟦e x⟧`. -/
noncomputable def filtrationIdempotentUniqueStepEquiv {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {r : ℕ} (F : Fin (r + 1) → Submodule R M)
    (hF0 : F 0 = ⊥) (hFr : F (Fin.last r) = ⊤)
    (e : Module.End R M) (he_idem : e.comp e = e)
    (he_pres : ∀ i : Fin (r + 1), ∀ x ∈ F i, e x ∈ F i)
    (k₀ : Fin r)
    (he_zero : ∀ j : Fin r, j ≠ k₀ → ∀ x ∈ F j.succ, e x ∈ F j.castSucc)
    (he_one : ∀ x ∈ F k₀.succ, x - e x ∈ F k₀.castSucc) :
    LinearMap.range e ≃ₗ[R]
      (F k₀.succ ⧸ Submodule.comap (F k₀.succ).subtype (F k₀.castSucc)) := by
  have hbelow : ∀ (n : ℕ) (hn : n ≤ k₀.1) (x : M), x ∈ F ⟨n, Nat.lt_succ_of_le (hn.trans k₀.2.le)⟩ →
      e x = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ x hx
      have h0 : x = 0 := (Submodule.mem_bot _).mp (hF0 ▸ hx)
      rw [h0, map_zero]
    | succ n ih =>
      intro hn x hx
      let j : Fin r := ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hn.trans k₀.2.le)⟩
      have hne : j ≠ k₀ := fun h ↦ by
        have : n = k₀.1 := congrArg Fin.val h
        omega
      have hex : e x ∈ F j.castSucc := he_zero j hne x hx
      have h1 : e (e x) = e x := LinearMap.congr_fun he_idem x
      rw [← h1]
      exact ih (Nat.le_of_succ_le hn) (e x) hex
  have habove : ∀ (n : ℕ) (hn : n ≤ r), k₀.1 + 1 ≤ n →
      ∀ x ∈ F ⟨n, Nat.lt_succ_of_le hn⟩, e x ∈ F k₀.succ := by
    intro n
    induction n with
    | zero => intro _ hle; omega
    | succ n ih =>
      intro hn hle x hx
      by_cases heq : n = k₀.1
      · subst heq
        exact he_pres k₀.succ x hx
      · have hgt : k₀.1 + 1 ≤ n := by omega
        let j : Fin r := ⟨n, hn⟩
        have hne : j ≠ k₀ := fun h ↦ heq (congrArg Fin.val h)
        have hex : e x ∈ F j.castSucc := he_zero j hne x hx
        have h1 : e (e x) = e x := LinearMap.congr_fun he_idem x
        rw [← h1]
        exact ih (Nat.le_of_succ_le hn) hgt (e x) hex
  have hrange_le : ∀ y ∈ LinearMap.range e, y ∈ F k₀.succ := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ F ⟨r, Nat.lt_succ_self r⟩ := by
      rw [show (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r from rfl, hFr]; trivial
    exact habove r le_rfl k₀.2 x hx
  let P := Submodule.comap (F k₀.succ).subtype (F k₀.castSucc)
  let fwd : LinearMap.range e →ₗ[R] (F k₀.succ ⧸ P) :=
    { toFun := fun y ↦ Submodule.Quotient.mk ⟨y.1, hrange_le y.1 y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · intro y₁ y₂ h
    have hsub : y₁.1 - y₂.1 ∈ F k₀.castSucc := by
      have hq : Submodule.Quotient.mk (p := P) ⟨y₁.1 - y₂.1, (F k₀.succ).sub_mem
          (hrange_le y₁.1 y₁.2) (hrange_le y₂.1 y₂.2)⟩ = 0 := by
        rw [← sub_eq_zero.mpr h]; rfl
      exact (Submodule.Quotient.mk_eq_zero P).mp hq
    have hey : e (y₁.1 - y₂.1) = y₁.1 - y₂.1 := by
      obtain ⟨x₁, hx₁⟩ := y₁.2
      obtain ⟨x₂, hx₂⟩ := y₂.2
      rw [map_sub, ← hx₁, ← hx₂]
      exact congrArg₂ (· - ·) (LinearMap.congr_fun he_idem x₁) (LinearMap.congr_fun he_idem x₂)
    have h0 : e (y₁.1 - y₂.1) = 0 := hbelow k₀.1 le_rfl _ hsub
    exact Subtype.ext (sub_eq_zero.mp (hey.symm.trans h0))
  · intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective P q
    refine ⟨⟨e x, ⟨x, rfl⟩⟩, ?_⟩
    change Submodule.Quotient.mk (p := P) ⟨e x, _⟩ = Submodule.Quotient.mk (p := P) ⟨x, hx⟩
    rw [eq_comm, Submodule.Quotient.eq]
    exact he_one x hx

theorem filtrationIdempotentUniqueStepEquiv_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {r : ℕ} (F : Fin (r + 1) → Submodule R M)
    (hF0 : F 0 = ⊥) (hFr : F (Fin.last r) = ⊤)
    (e : Module.End R M) (he_idem : e.comp e = e)
    (he_pres : ∀ i : Fin (r + 1), ∀ x ∈ F i, e x ∈ F i)
    (k₀ : Fin r)
    (he_zero : ∀ j : Fin r, j ≠ k₀ → ∀ x ∈ F j.succ, e x ∈ F j.castSucc)
    (he_one : ∀ x ∈ F k₀.succ, x - e x ∈ F k₀.castSucc)
    (x : M) (hx : x ∈ F k₀.succ) :
    filtrationIdempotentUniqueStepEquiv F hF0 hFr e he_idem he_pres k₀ he_zero he_one
        ⟨e x, ⟨x, rfl⟩⟩ =
      Submodule.Quotient.mk ⟨x, hx⟩ := by
  let P := Submodule.comap (F k₀.succ).subtype (F k₀.castSucc)
  change Submodule.Quotient.mk (p := P) ⟨e x, _⟩ = Submodule.Quotient.mk (p := P) ⟨x, hx⟩
  rw [eq_comm, Submodule.Quotient.eq]
  exact he_one x hx

end CentralPolynomial

/-! ### 3. Diagonal `(A ⊗[K] U(L))`-Module Structure on `DeformedTensor K M E` -/

/-- Wrapper for `M ⊗[K] E` carrying the diagonal `(A ⊗[K] U(L))`-module structure without any
typeclass diamond with Mathlib's `TensorProduct.leftModule`. -/
@[ext]
structure DeformedTensor (K : Type) [Field K]
    (M : Type*) [AddCommGroup M] [Module K M]
    (E : Type*) [AddCommGroup E] [Module K E] where
  /-- Underlying tensor in `M ⊗[K] E`. -/
  val : M ⊗[K] E

namespace DeformedTensor

section BasicInstances

variable {K : Type} [Field K]
  {M : Type*} [AddCommGroup M] [Module K M]
  {E : Type*} [AddCommGroup E] [Module K E]

/-- Pure tensor constructor `m ⊗ₜ e` in `DeformedTensor K M E`. -/
noncomputable def tmul (m : M) (e : E) : DeformedTensor K M E := ⟨m ⊗ₜ[K] e⟩

noncomputable instance : Zero (DeformedTensor K M E) := ⟨⟨0⟩⟩

noncomputable instance : Add (DeformedTensor K M E) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

noncomputable instance : Neg (DeformedTensor K M E) := ⟨fun x ↦ ⟨-x.val⟩⟩

noncomputable instance : Sub (DeformedTensor K M E) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp] theorem val_zero : (0 : DeformedTensor K M E).val = 0 := rfl

@[simp] theorem val_add (x y : DeformedTensor K M E) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : DeformedTensor K M E) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : DeformedTensor K M E) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_tmul (m : M) (e : E) : (tmul (K := K) m e).val = m ⊗ₜ[K] e := rfl

noncomputable instance instAddCommGroup : AddCommGroup (DeformedTensor K M E) where
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val
  add_comm a b := by ext; exact add_comm a.val b.val

noncomputable instance instModuleK : Module K (DeformedTensor K M E) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by ext; exact one_smul K x.val
  mul_smul c₁ c₂ x := by ext; exact mul_smul c₁ c₂ x.val
  smul_zero c := by ext; exact smul_zero c
  smul_add c x y := by ext; exact smul_add c x.val y.val
  add_smul c₁ c₂ x := by ext; exact add_smul c₁ c₂ x.val
  zero_smul x := by ext; exact zero_smul K x.val

@[simp] theorem val_smul_K (c : K) (x : DeformedTensor K M E) :
    (c • x).val = c • x.val := rfl

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → DeformedTensor K M E) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]

@[simp] theorem tmul_zero (m : M) : tmul (K := K) m (0 : E) = 0 := by
  ext; exact TensorProduct.tmul_zero E m

@[simp] theorem zero_tmul (e : E) : tmul (K := K) (0 : M) e = 0 := by
  ext; exact TensorProduct.zero_tmul M e

theorem add_tmul (m₁ m₂ : M) (e : E) :
    tmul (K := K) (m₁ + m₂) e = tmul (K := K) m₁ e + tmul (K := K) m₂ e := by
  ext; exact TensorProduct.add_tmul m₁ m₂ e

theorem tmul_add (m : M) (e₁ e₂ : E) :
    tmul (K := K) m (e₁ + e₂) = tmul (K := K) m e₁ + tmul (K := K) m e₂ := by
  ext; exact TensorProduct.tmul_add m e₁ e₂

theorem sub_tmul (m₁ m₂ : M) (e : E) :
    tmul (K := K) (m₁ - m₂) e = tmul (K := K) m₁ e - tmul (K := K) m₂ e := by
  ext; exact TensorProduct.sub_tmul m₁ m₂ e

theorem tmul_neg (m : M) (e : E) :
    tmul (K := K) m (-e) = -tmul (K := K) m e := by
  ext; exact TensorProduct.tmul_neg m e

theorem smul_tmul_K (c : K) (m : M) (e : E) :
    tmul (K := K) (c • m) e = tmul (K := K) m (c • e) := by
  ext; exact TensorProduct.smul_tmul c m e

theorem tmul_smul_K (c : K) (m : M) (e : E) :
    tmul (K := K) m (c • e) = c • tmul (K := K) m e := by
  ext; exact TensorProduct.tmul_smul c m e

theorem sum_tmul {ι : Type*} (s : Finset ι) (f : ι → M) (e : E) :
    tmul (K := K) (∑ i ∈ s, f i) e = ∑ i ∈ s, tmul (K := K) (f i) e := by
  ext; rw [val_tmul, TensorProduct.sum_tmul, val_sum]; rfl

theorem tmul_sum {ι : Type*} (s : Finset ι) (m : M) (f : ι → E) :
    tmul (K := K) m (∑ i ∈ s, f i) = ∑ i ∈ s, tmul (K := K) m (f i) := by
  ext; rw [val_tmul, TensorProduct.tmul_sum, val_sum]; rfl

/-- Induction principle on `DeformedTensor K M E`. -/
@[elab_as_elim]
theorem inductionOn {p : DeformedTensor K M E → Prop} (z : DeformedTensor K M E)
    (tmul_case : ∀ (m : M) (e : E), p (tmul (K := K) m e))
    (add_case : ∀ z₁ z₂, p z₁ → p z₂ → p (z₁ + z₂)) : p z := by
  rcases z with ⟨t⟩
  exact TensorProduct.inductionOn (motive := fun t ↦ p ⟨t⟩) t tmul_case fun t₁ t₂ h₁ h₂ ↦
    add_case ⟨t₁⟩ ⟨t₂⟩ h₁ h₂

section AlgebraScalar

variable {A : Type u} [CommRing A] [Algebra K A] [Module A M] [IsScalarTower K A M]

noncomputable instance instModuleA : Module A (DeformedTensor K M E) where
  smul a x := ⟨a • x.val⟩
  one_smul x := by ext; exact one_smul A x.val
  mul_smul a₁ a₂ x := by ext; exact mul_smul a₁ a₂ x.val
  smul_zero a := by ext; exact smul_zero a
  smul_add a x y := by ext; exact smul_add a x.val y.val
  add_smul a₁ a₂ x := by ext; exact add_smul a₁ a₂ x.val
  zero_smul x := by ext; exact zero_smul A x.val

instance instIsScalarTowerKA : IsScalarTower K A (DeformedTensor K M E) where
  smul_assoc c a x := by ext; exact smul_assoc c a x.val

@[simp] theorem val_smul_A (a : A) (x : DeformedTensor K M E) :
    (a • x).val = a • x.val := rfl

theorem smul_tmul_A (a : A) (m : M) (e : E) :
    a • tmul (K := K) m e = tmul (K := K) (a • m) e := by
  ext; exact (TensorProduct.smul_tmul' a m e).symm

end AlgebraScalar

/-- Canonical `A`-linear equivalence `DeformedTensor K M E ≃ₗ[A] (M ⊗[K] E)`. -/
noncomputable def valEquiv (A : Type u) [CommRing A] [Algebra K A]
    [Module A M] [IsScalarTower K A M] :
    DeformedTensor K M E ≃ₗ[A] (M ⊗[K] E) where
  toFun := DeformedTensor.val
  invFun := DeformedTensor.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem valEquiv_apply (A : Type u) [CommRing A] [Algebra K A]
    [Module A M] [IsScalarTower K A M] (x : DeformedTensor K M E) :
    valEquiv A x = x.val := rfl

@[simp] theorem valEquiv_symm_apply (A : Type u) [CommRing A] [Algebra K A]
    [Module A M] [IsScalarTower K A M] (t : M ⊗[K] E) :
    (valEquiv A).symm t = ⟨t⟩ := rfl

end BasicInstances

section DeformedAction

variable {K : Type} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
  {A : Type u} [CommRing A] [Algebra K A]
  {M : Type*} [AddCommGroup M] [Module K M] [Module A M]
  [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K A M]
  [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M]
  {E : Type*} [AddCommGroup E] [Module K E] [LieRingModule L E] [LieModule K L E]

/-- The underlying `L`-action on an `(A ⊗[K] U(L))`-module `M` via `1 ⊗ₜ ι(x)`. -/
noncomputable def deformedLieEnd (x : L) : Module.End K M where
  toFun m := ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
    _root_.UniversalEnvelopingAlgebra K L)) • m
  map_add' m₁ m₂ := smul_add _ m₁ m₂
  map_smul' c m := by
    change ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
      _root_.UniversalEnvelopingAlgebra K L)) • (c • m) =
      c • (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
        _root_.UniversalEnvelopingAlgebra K L)) • m)
    rw [smul_comm]

/-- Canonical `K`-algebra representation `A ⊗[K] U(L) →ₐ[K] End_K(M ⊗[K] E)`. -/
noncomputable def deformedTensorAlgHom :
    (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) →ₐ[K] Module.End K (M ⊗[K] E) := by
  let _ : LieRing (Module.End K (M ⊗[K] E)) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (Module.End K (M ⊗[K] E)) := LieAlgebra.ofAssociativeAlgebra
  let lieHom : L →ₗ⁅K⁆ Module.End K (M ⊗[K] E) :=
    { toFun := fun x ↦
        TensorProduct.map (deformedLieEnd (K := K) (L := L) (A := A) (M := M) x) LinearMap.id +
          TensorProduct.map LinearMap.id (LieModule.toEnd K L E x)
      map_add' := fun x y ↦ TensorProduct.ext' fun m e ↦ by
        simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, deformedLieEnd,
          LinearMap.coe_mk, AddHom.coe_mk, map_add, TensorProduct.tmul_add, add_smul,
          TensorProduct.add_tmul]
        abel
      map_smul' := fun c x ↦ TensorProduct.ext' fun m e ↦ by
        simp only [RingHom.id_apply, LinearMap.add_apply, LinearMap.smul_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, deformedLieEnd, LinearMap.coe_mk,
          AddHom.coe_mk, map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add]
        congr 1; congr 1
        rw [← TensorProduct.smul_tmul', smul_assoc]
      map_lie' := fun {x y} ↦ TensorProduct.ext' fun m e ↦ by
        have hlieM : ∀ u : M,
            deformedLieEnd (K := K) (L := L) (A := A) (M := M) ⁅x, y⁆ u =
              deformedLieEnd (K := K) (L := L) (A := A) (M := M) x
                (deformedLieEnd (K := K) (L := L) (A := A) (M := M) y u) -
              deformedLieEnd (K := K) (L := L) (A := A) (M := M) y
                (deformedLieEnd (K := K) (L := L) (A := A) (M := M) x u) := fun u ↦ by
          have hι : (_root_.UniversalEnvelopingAlgebra.ι K ⁅x, y⁆ :
              _root_.UniversalEnvelopingAlgebra K L) =
              _root_.UniversalEnvelopingAlgebra.ι K x * _root_.UniversalEnvelopingAlgebra.ι K y -
              _root_.UniversalEnvelopingAlgebra.ι K y *
                _root_.UniversalEnvelopingAlgebra.ι K x := by
            simp [LieHom.map_lie, Ring.lie_def]
          simp only [deformedLieEnd, LinearMap.coe_mk, AddHom.coe_mk, hι, TensorProduct.tmul_sub,
            sub_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
          LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add, hlieM,
          TensorProduct.sub_tmul, LieModule.toEnd_apply_apply, lie_lie, TensorProduct.tmul_sub]
        abel }
  exact Algebra.TensorProduct.lift
    (Algebra.lsmul K K (M ⊗[K] E))
    (_root_.UniversalEnvelopingAlgebra.lift K lieHom)
    fun a u ↦ by
      induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
      | algebraMap c =>
        rw [AlgHom.commutes]
        exact (Algebra.commutes c _).symm
      | ι x =>
        rw [_root_.UniversalEnvelopingAlgebra.lift_ι_apply]
        change Algebra.lsmul K K (M ⊗[K] E) a * lieHom x =
          lieHom x * Algebra.lsmul K K (M ⊗[K] E) a
        refine TensorProduct.ext' fun m e ↦ ?_
        simp only [mul_apply_eq_comp, Algebra.lsmul_coe, LinearMap.add_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, lieHom, LieHom.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, deformedLieEnd]
        change a • ((((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
              _root_.UniversalEnvelopingAlgebra K L)) • m) ⊗ₜ[K] e + m ⊗ₜ[K] ⁅x, e⁆) =
          (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
              _root_.UniversalEnvelopingAlgebra K L)) • (a • m)) ⊗ₜ[K] e +
            (a • m) ⊗ₜ[K] ⁅x, e⁆
        rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        congr 1
        have hcomm : a • (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
              _root_.UniversalEnvelopingAlgebra K L)) • m) =
            ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
              _root_.UniversalEnvelopingAlgebra K L)) • (a • m) := by
          rw [← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) a,
            ← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) a,
            smul_smul, smul_smul]
          congr 1
          change (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) *
              ((1 : A) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K x) =
            ((1 : A) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K x) *
              (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L))
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hcomm]
      | mul u₁ u₂ h₁ h₂ =>
        rw [map_mul]; exact h₁.mul_right h₂
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add]; exact h₁.add_right h₂

/-- Diagonal `(A ⊗[K] U(L))`-module instance on `DeformedTensor K M E`. -/
noncomputable instance instModuleTensorUEA :
    Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) (DeformedTensor K M E) where
  smul r x := ⟨deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E) r x.val⟩
  one_smul x := by
    ext
    change deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E) 1 x.val = x.val
    simp
  mul_smul r₁ r₂ x := by
    ext
    change deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E) (r₁ * r₂) x.val =
      deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E) r₁
        (deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E) r₂ x.val)
    rw [map_mul]; rfl
  smul_zero r := by ext; exact map_zero _
  smul_add r x y := by ext; exact map_add _ x.val y.val
  add_smul r₁ r₂ x := by
    ext
    change deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E) (r₁ + r₂) x.val = _
    rw [map_add]; rfl
  zero_smul x := by
    ext
    change deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E) 0 x.val = 0
    rw [map_zero]; rfl

instance instIsScalarTowerA :
    IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) (DeformedTensor K M E) where
  smul_assoc a r z := by
    ext
    change (deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E) (a • r)) z.val =
      a • (deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E) r) z.val
    rw [Algebra.smul_def, map_mul]
    change (deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E)
        (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)))
      ((deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E) r) z.val) = _
    simp only [deformedTensorAlgHom, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
      Algebra.lsmul_coe]

instance instIsScalarTowerK :
    IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) (DeformedTensor K M E) where
  smul_assoc c r z := by
    rw [← algebraMap_smul A c, smul_assoc, algebraMap_smul]

theorem smul_tmul_alg (a : A) (m : M) (e : E) :
    (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) • tmul (K := K) m e =
      tmul (K := K) (a • m) e := by
  ext
  change (deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E)
      (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L))) (m ⊗ₜ[K] e) = (a • m) ⊗ₜ[K] e
  simp only [deformedTensorAlgHom, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
    Algebra.lsmul_coe]
  exact TensorProduct.smul_tmul' a m e

theorem smul_tmul_ι (x : L) (m : M) (e : E) :
    ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
        _root_.UniversalEnvelopingAlgebra K L)) • tmul (K := K) m e =
      tmul (K := K) (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
        _root_.UniversalEnvelopingAlgebra K L)) • m) e + tmul (K := K) m ⁅x, e⁆ := by
  ext
  change (deformedTensorAlgHom (L := L) (A := A) (M := M) (E := E)
    ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
      _root_.UniversalEnvelopingAlgebra K L))) (m ⊗ₜ[K] e) = _
  simp only [deformedTensorAlgHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    _root_.UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.coe_mk,
    LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, deformedLieEnd,
    LinearMap.coe_mk, AddHom.coe_mk, LieModule.toEnd_apply_apply]
  rfl

omit [Module K M] [IsScalarTower K A M]
  [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M] in
/-- Helper criterion: an `A`-linear map `f : M →ₗ[A] N` between `(A ⊗[K] U(L))`-modules is
`(A ⊗[K] U(L))`-linear iff it intertwines `1 ⊗ₜ ι(x)` for all `x : L`. -/
theorem map_smul_of_map_ι {N : Type*} [AddCommGroup N] [Module A N]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N]
    (f : M →ₗ[A] N)
    (hι : ∀ (x : L) (z : M),
      f (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
          _root_.UniversalEnvelopingAlgebra K L)) • z) =
        ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
          _root_.UniversalEnvelopingAlgebra K L)) • f z)
    (r : A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) (z : M) :
    f (r • z) = r • f z := by
  have h1u : ∀ (u : _root_.UniversalEnvelopingAlgebra K L) (w : M),
      f (((1 : A) ⊗ₜ[K] u) • w) = ((1 : A) ⊗ₜ[K] u) • f w := by
    intro u
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | algebraMap c =>
      intro w
      have hc : (1 : A) ⊗ₜ[K] algebraMap K (_root_.UniversalEnvelopingAlgebra K L) c =
          (algebraMap K A c) ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [hc]
      have h1 : (algebraMap K A c ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) • w =
          (algebraMap K A c) • w := by
        rw [← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L)
          (algebraMap K A c)]; rfl
      have h2 : (algebraMap K A c ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) • f w =
          (algebraMap K A c) • f w := by
        rw [← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L)
          (algebraMap K A c)]; rfl
      rw [h1, h2, f.map_smul]
    | ι x => exact hι x
    | mul u₁ u₂ h₁ h₂ =>
      intro w
      have hm : (1 : A) ⊗ₜ[K] (u₁ * u₂) = ((1 : A) ⊗ₜ[K] u₁) * ((1 : A) ⊗ₜ[K] u₂) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hm, mul_smul, mul_smul, h₁, h₂]
    | add u₁ u₂ h₁ h₂ =>
      intro w
      rw [TensorProduct.tmul_add, add_smul, map_add, add_smul, h₁, h₂]
  induction r using TensorProduct.inductionOn with
  | add r₁ r₂ h₁ h₂ => rw [add_smul, map_add, add_smul, h₁, h₂]
  | tmul a u =>
    have hmul : a ⊗ₜ[K] u = (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) *
        ((1 : A) ⊗ₜ[K] u) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul, mul_smul, mul_smul]
    have ha : ∀ (v : M),
        f ((a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) • v) =
          (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) • f v := fun v ↦ by
      have h1 : (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) • v = a • v := by
        rw [← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) a]; rfl
      have h2 : (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) • f v = a • f v := by
        rw [← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) a]; rfl
      rw [h1, h2, f.map_smul]
    rw [ha, h1u]

/-- Functoriality in the first factor: an `(A ⊗[K] U(L))`-linear map `f : M →ₗ[A ⊗ U] M₂` induces
an `(A ⊗[K] U(L))`-linear map `DeformedTensor K M E →ₗ[A ⊗ U] DeformedTensor K M₂ E`. -/
noncomputable def mapLeft {M₂ : Type*} [AddCommGroup M₂] [Module K M₂] [Module A M₂]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₂] [IsScalarTower K A M₂]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₂]
    [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₂]
    (f : M →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] M₂) :
    DeformedTensor K M E →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] DeformedTensor K M₂ E :=
  let fA : DeformedTensor K M E →ₗ[A] DeformedTensor K M₂ E :=
    (valEquiv A).symm.toLinearMap.comp
      ((TensorProduct.AlgebraTensorModule.map (f.restrictScalars A)
        (LinearMap.id : E →ₗ[K] E)).comp (valEquiv A).toLinearMap)
  { toFun := fA
    map_add' := fA.map_add
    map_smul' := fun r z ↦ map_smul_of_map_ι (L := L) fA (fun x w ↦ by
      induction w using inductionOn with
      | add_case w₁ w₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
      | tmul_case m e =>
        rw [smul_tmul_ι, map_add]
        change tmul (K := K) (f (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
            _root_.UniversalEnvelopingAlgebra K L)) • m)) e + tmul (K := K) (f m) ⁅x, e⁆ =
          ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
            _root_.UniversalEnvelopingAlgebra K L)) • tmul (K := K) (f m) e
        rw [f.map_smul, smul_tmul_ι]) r z }

@[simp]
theorem mapLeft_tmul {M₂ : Type*} [AddCommGroup M₂] [Module K M₂] [Module A M₂]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₂] [IsScalarTower K A M₂]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₂]
    [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₂]
    (f : M →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] M₂) (m : M) (e : E) :
    mapLeft (E := E) f (tmul (K := K) m e) = tmul (K := K) (f m) e := rfl

theorem mapLeft_comp {M₂ M₃ : Type*} [AddCommGroup M₂] [Module K M₂] [Module A M₂]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₂] [IsScalarTower K A M₂]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₂]
    [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₂]
    [AddCommGroup M₃] [Module K M₃] [Module A M₃]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₃] [IsScalarTower K A M₃]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₃]
    [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) M₃]
    (g : M₂ →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] M₃)
    (f : M →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] M₂) :
    mapLeft (E := E) (g.comp f) = (mapLeft (E := E) g).comp (mapLeft (E := E) f) :=
  LinearMap.ext fun z ↦ by
    induction z using inductionOn with
    | tmul_case m e => rfl
    | add_case z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

theorem mapLeft_id :
    mapLeft (E := E) (LinearMap.id : M →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] M) =
      LinearMap.id :=
  LinearMap.ext fun z ↦ by
    induction z using inductionOn with
    | tmul_case m e => rfl
    | add_case z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Canonical evaluation counit
`DeformedTensor K (DeformedTensor K N (Dual K E)) E →ₗ[A ⊗ U] N`,
sending `(n ⊗ₜ f) ⊗ₜ v ↦ f(v) • n`. -/
noncomputable def evalCounit
    {N : Type*} [AddCommGroup N] [Module K N] [Module A N]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N] [IsScalarTower K A N]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N]
    [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N] :
    DeformedTensor K (DeformedTensor K N (Dual K E)) E →ₗ[
      A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] N :=
  let inner : (N ⊗[K] Dual K E) →ₗ[K] (E →ₗ[K] N) :=
    TensorProduct.lift
      { toFun := fun n ↦
          { toFun := fun f ↦
              { toFun := fun v ↦ (f v) • n
                map_add' := fun v₁ v₂ ↦ by rw [map_add, add_smul]
                map_smul' := fun c v ↦ by rw [map_smul, smul_eq_mul, mul_smul]; rfl }
            map_add' := fun f₁ f₂ ↦ LinearMap.ext fun v ↦ by
              simp [LinearMap.add_apply, add_smul]
            map_smul' := fun c f ↦ LinearMap.ext fun v ↦ by
              simp [LinearMap.smul_apply, smul_eq_mul, mul_smul] }
        map_add' := fun n₁ n₂ ↦ LinearMap.ext fun f ↦ LinearMap.ext fun v ↦ smul_add _ n₁ n₂
        map_smul' := fun c n ↦ LinearMap.ext fun f ↦ LinearMap.ext fun v ↦ smul_comm (f v) c n }
  let evK : (DeformedTensor K N (Dual K E) ⊗[K] E) →ₗ[K] N :=
    TensorProduct.lift
      { toFun := fun t ↦ inner t.val
        map_add' := fun t₁ t₂ ↦ inner.map_add t₁.val t₂.val
        map_smul' := fun c t ↦ inner.map_smul c t.val }
  let evA : DeformedTensor K (DeformedTensor K N (Dual K E)) E →ₗ[A] N :=
    { toFun := fun z ↦ evK z.val
      map_add' := fun z₁ z₂ ↦ evK.map_add z₁.val z₂.val
      map_smul' := fun a z ↦ by
        induction z using inductionOn with
        | add_case z₁ z₂ h₁ h₂ => simp only [smul_add, map_add, val_add, h₁, h₂]
        | tmul_case t v =>
          induction t using inductionOn with
          | add_case t₁ t₂ h₁ h₂ => simp only [add_tmul, smul_add, val_add, map_add, h₁, h₂]
          | tmul_case n f =>
            change evK ((a • tmul (K := K) n f) ⊗ₜ[K] v) = a • evK (tmul (K := K) n f ⊗ₜ[K] v)
            rw [smul_tmul_A]
            simp only [evK, inner, TensorProduct.lift.tmul, val_tmul, LinearMap.coe_mk,
              AddHom.coe_mk]
            rw [smul_comm] }
  { toFun := evA
    map_add' := evA.map_add
    map_smul' := fun r z ↦ map_smul_of_map_ι (L := L) evA (fun x w ↦ by
      induction w using inductionOn with
      | add_case w₁ w₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
      | tmul_case t v =>
        induction t using inductionOn with
        | add_case t₁ t₂ h₁ h₂ => simp only [add_tmul, smul_add, map_add, h₁, h₂]
        | tmul_case n f =>
          rw [smul_tmul_ι, smul_tmul_ι, add_tmul, map_add, map_add]
          change f v • (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
              _root_.UniversalEnvelopingAlgebra K L)) • n) +
              (⁅x, f⁆ v) • n + (f ⁅x, v⁆) • n =
            ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
              _root_.UniversalEnvelopingAlgebra K L)) • (f v • n)
          have hkill : (⁅x, f⁆ v) • n + (f ⁅x, v⁆) • n = 0 := by
            change (-f ⁅x, v⁆) • n + (f ⁅x, v⁆) • n = 0
            rw [neg_smul, neg_add_cancel]
          rw [add_assoc, hkill, add_zero, smul_comm]) r z }

@[simp]
theorem evalCounit_tmul
    {N : Type*} [AddCommGroup N] [Module K N] [Module A N]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N] [IsScalarTower K A N]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N]
    [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N]
    (n : N) (f : Dual K E) (v : E) :
    evalCounit (L := L) (A := A) (tmul (K := K) (tmul (K := K) n f) v) = (f v) • n := rfl

/-- **Deformed Tensor–Dual Hom Adjunction**: for any finite-dimensional `K`-linear `L`-module `E`,
`(DeformedTensor K M E →ₗ[A ⊗ U] N) ≃ₗ[A] (M →ₗ[A ⊗ U] DeformedTensor K N (Dual K E))`. -/
noncomputable def dualHomEquiv [FiniteDimensional K E]
    {N : Type*} [AddCommGroup N] [Module K N] [Module A N]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N] [IsScalarTower K A N]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N]
    [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N] :
    (DeformedTensor K M E →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] N) ≃ₗ[A]
      (M →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] DeformedTensor K N (Dual K E)) := by
  classical
  let e : Basis (Fin (Module.finrank K E)) K E := Module.finBasis K E
  let toFun : (DeformedTensor K M E →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] N) →
      (M →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] DeformedTensor K N (Dual K E)) := fun φ ↦
    let fA : M →ₗ[A] DeformedTensor K N (Dual K E) :=
      { toFun := fun m ↦ ∑ i, tmul (K := K) (φ (tmul (K := K) m (e i))) (e.dualBasis i)
        map_add' := fun m₁ m₂ ↦ by
          simp only [add_tmul, map_add, Finset.sum_add_distrib]
        map_smul' := fun a m ↦ by
          simp only [RingHom.id_apply, Finset.smul_sum, smul_tmul_A]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hφa : φ (tmul (K := K) (a • m) (e i)) = a • φ (tmul (K := K) m (e i)) := by
            rw [← smul_tmul_A,
              ← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) a,
              ← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) a, φ.map_smul]
          rw [hφa] }
    { toFun := fA
      map_add' := fA.map_add
      map_smul' := fun r m ↦ map_smul_of_map_ι (L := L) fA (fun x m' ↦ by
        change ∑ i, tmul (K := K)
            (φ (tmul (K := K) (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
              _root_.UniversalEnvelopingAlgebra K L)) • m') (e i))) (e.dualBasis i) =
          ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
            _root_.UniversalEnvelopingAlgebra K L)) •
            ∑ i, tmul (K := K) (φ (tmul (K := K) m' (e i))) (e.dualBasis i)
        rw [Finset.smul_sum]
        simp_rw [smul_tmul_ι, Finset.sum_add_distrib]
        have hterm (i : Fin (Module.finrank K E)) :
            φ (tmul (K := K) (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
                _root_.UniversalEnvelopingAlgebra K L)) • m') (e i)) =
              ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
                _root_.UniversalEnvelopingAlgebra K L)) • φ (tmul (K := K) m' (e i)) -
              φ (tmul (K := K) m' ⁅x, e i⁆) := by
          have h1 := congrArg φ (smul_tmul_ι (A := A) x m' (e i))
          rw [φ.map_smul, map_add] at h1
          exact eq_sub_of_add_eq h1.symm
        simp_rw [hterm, sub_tmul, Finset.sum_sub_distrib]
        have hcancel :
            -∑ i, tmul (K := K) (φ (tmul (K := K) m' ⁅x, e i⁆)) (e.dualBasis i) =
              ∑ i, tmul (K := K) (φ (tmul (K := K) m' (e i))) ⁅x, e.dualBasis i⁆ := by
          have hexp_e (i : Fin (Module.finrank K E)) :
              ⁅x, e i⁆ = ∑ j, e.dualBasis j ⁅x, e i⁆ • e j := by
            simp
          have hdual_e (i : Fin (Module.finrank K E)) :
              ⁅x, e.dualBasis i⁆ = ∑ j, (-e.dualBasis i ⁅x, e j⁆) • e.dualBasis j := by
            ext v
            have hv : v = ∑ j, e.dualBasis j v • e j := by
              simp
            rw [LinearMap.sum_apply]
            change -(e.dualBasis i ⁅x, v⁆) = ∑ j, (-e.dualBasis i ⁅x, e j⁆) * e.dualBasis j v
            conv_lhs => rw [hv, lie_sum, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [lie_smul, map_smul, smul_eq_mul]; ring
          conv_lhs =>
            arg 1; arg 2; ext i
            rw [hexp_e i, tmul_sum, map_sum, sum_tmul]
          conv_rhs =>
            arg 2; ext j
            rw [hdual_e j, tmul_sum]
          rw [← Finset.sum_neg_distrib, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [tmul_smul_K,
            ← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L)
              (e.dualBasis i ⁅x, e j⁆),
            φ.map_smul, algebraMap_smul, smul_tmul_K, ← tmul_neg, ← neg_smul]
        rw [sub_eq_add_neg, hcancel]) r m }
  let invFun : (M →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] DeformedTensor K N (Dual K E)) →
      (DeformedTensor K M E →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] N) := fun ψ ↦
    (evalCounit (L := L) (A := A)).comp (mapLeft (E := E) ψ)
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun φ ↦ LinearMap.ext fun z ↦ by
        refine inductionOn z (fun m v ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ by
          simp only [map_add, h₁, h₂])
        change evalCounit (L := L) (A := A) (tmul (K := K)
            (∑ i, tmul (K := K) (φ (tmul (K := K) m (e i))) (e.dualBasis i)) v) =
          φ (tmul (K := K) m v)
        rw [sum_tmul, map_sum]
        simp_rw [evalCounit_tmul]
        calc ∑ i, (e.dualBasis i v) • φ (tmul (K := K) m (e i))
            = φ (∑ i, (e.dualBasis i v) • tmul (K := K) m (e i)) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L)
                (e.dualBasis i v),
                ← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L)
                (e.dualBasis i v), φ.map_smul]
          _ = φ (tmul (K := K) m (∑ i, e.dualBasis i v • e i)) := by
              congr 1; rw [tmul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ (tmul_smul_K _ _ _).symm
          _ = φ (tmul (K := K) m v) := by
              congr 2; simp_rw [e.dualBasis_apply]; exact e.sum_repr v
      right_inv := fun ψ ↦ LinearMap.ext fun m ↦ by
        change ∑ i, tmul (K := K)
            (evalCounit (L := L) (A := A) (tmul (K := K) (ψ m) (e i))) (e.dualBasis i) = ψ m
        refine inductionOn (ψ m) (fun n f ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
          simp only [add_tmul, map_add, Finset.sum_add_distrib, h₁, h₂])
        have hf : ∑ i, f (e i) • e.dualBasis i = f := by
          ext v
          change (∑ i, (f (e i) • e.dualBasis i : E →ₗ[K] K)) v = f v
          rw [LinearMap.sum_apply]
          nth_rw 2 [← e.sum_repr v]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [LinearMap.smul_apply, smul_eq_mul, map_smul, smul_eq_mul, e.dualBasis_apply,
            mul_comm]
        simp_rw [evalCounit_tmul]
        calc ∑ i, tmul (K := K) ((f (e i)) • n) (e.dualBasis i)
            = ∑ i, tmul (K := K) n (f (e i) • e.dualBasis i) :=
              Finset.sum_congr rfl fun i _ ↦ smul_tmul_K _ _ _
          _ = tmul (K := K) n (∑ i, f (e i) • e.dualBasis i) := (tmul_sum _ _ _).symm
          _ = tmul (K := K) n f := by rw [hf]
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun m ↦ by
        change ∑ i, tmul (K := K) (φ₁ (tmul (K := K) m (e i)) + φ₂ (tmul (K := K) m (e i)))
              (e.dualBasis i) =
          (∑ i, tmul (K := K) (φ₁ (tmul (K := K) m (e i))) (e.dualBasis i)) +
            ∑ i, tmul (K := K) (φ₂ (tmul (K := K) m (e i))) (e.dualBasis i)
        simp_rw [add_tmul, Finset.sum_add_distrib]
      map_smul' := fun a φ ↦ LinearMap.ext fun m ↦ by
        change ∑ i, tmul (K := K) (a • φ (tmul (K := K) m (e i))) (e.dualBasis i) =
          a • ∑ i, tmul (K := K) (φ (tmul (K := K) m (e i))) (e.dualBasis i)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (smul_tmul_A a _ _).symm }

theorem dualHomEquiv_symm_apply [FiniteDimensional K E]
    {N : Type*} [AddCommGroup N] [Module K N] [Module A N]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N] [IsScalarTower K A N]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N]
    [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N]
    (ψ : M →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] DeformedTensor K N (Dual K E)) :
    (dualHomEquiv (L := L) (A := A) (M := M) (E := E) (N := N)).symm ψ =
      (evalCounit (L := L) (A := A)).comp (mapLeft (E := E) ψ) := rfl

/-- Codomain naturality of `dualHomEquiv`: `dualHomEquiv (g ∘ φ) = mapLeft g ∘ dualHomEquiv φ`. -/
theorem dualHomEquiv_comp_right [FiniteDimensional K E]
    {N₁ N₂ : Type*} [AddCommGroup N₁] [Module K N₁] [Module A N₁]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N₁] [IsScalarTower K A N₁]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N₁]
    [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N₁]
    [AddCommGroup N₂] [Module K N₂] [Module A N₂]
    [Module (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N₂] [IsScalarTower K A N₂]
    [IsScalarTower A (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N₂]
    [IsScalarTower K (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) N₂]
    (g : N₁ →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] N₂)
    (φ : DeformedTensor K M E →ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L] N₁) :
    dualHomEquiv (L := L) (A := A) (M := M) (E := E) (N := N₂) (g.comp φ) =
      (mapLeft (E := Dual K E) g).comp
        (dualHomEquiv (L := L) (A := A) (M := M) (E := E) (N := N₁) φ) := by
  apply (dualHomEquiv (L := L) (A := A) (M := M) (E := E) (N := N₂)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext z
  refine inductionOn z (fun m v ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  rw [dualHomEquiv_symm_apply, LinearMap.comp_apply, LinearMap.comp_apply, mapLeft_tmul,
    LinearMap.comp_apply]
  have h1 : ∀ t : DeformedTensor K N₁ (Dual K E),
      evalCounit (L := L) (A := A) (tmul (K := K) (mapLeft (E := Dual K E) g t) v) =
        g (evalCounit (L := L) (A := A) (tmul (K := K) t v)) := fun t ↦ by
    refine inductionOn t (fun n f ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
      simp only [map_add, add_tmul, h₁, h₂])
    rw [mapLeft_tmul, evalCounit_tmul, evalCounit_tmul,
      ← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) (f v),
      ← algebraMap_smul (A ⊗[K] _root_.UniversalEnvelopingAlgebra K L) (f v), g.map_smul]
  rw [h1]
  have h2 := LinearMap.congr_fun
    ((dualHomEquiv (L := L) (A := A) (M := M) (E := E) (N := N₁)).symm_apply_apply φ)
    (tmul (K := K) m v)
  rw [dualHomEquiv_symm_apply, LinearMap.comp_apply, mapLeft_tmul] at h2
  rw [h2]

/-- Associativity equivalence
`DeformedTensor K (DeformedTensor K M E₁) E₂ ≃ₗ[A ⊗ U] DeformedTensor K M (E₁ ⊗[K] E₂)`. -/
noncomputable def assocEquiv
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module K E₁] [LieRingModule L E₁] [LieModule K L E₁]
    [AddCommGroup E₂] [Module K E₂] [LieRingModule L E₂] [LieModule K L E₂] :
    DeformedTensor K (DeformedTensor K M E₁) E₂ ≃ₗ[A ⊗[K] _root_.UniversalEnvelopingAlgebra K L]
      DeformedTensor K M (E₁ ⊗[K] E₂) :=
  let eA : DeformedTensor K (DeformedTensor K M E₁) E₂ ≃ₗ[A] DeformedTensor K M (E₁ ⊗[K] E₂) :=
    (valEquiv A).trans <|
      (TensorProduct.AlgebraTensorModule.congr (valEquiv A) (LinearEquiv.refl K E₂)).trans <|
        (TensorProduct.AlgebraTensorModule.assoc K K A M E₁ E₂).trans (valEquiv A).symm
  { toFun := eA
    invFun := eA.symm
    left_inv := eA.left_inv
    right_inv := eA.right_inv
    map_add' := eA.map_add
    map_smul' := fun r z ↦ map_smul_of_map_ι (L := L) eA.toLinearMap (fun x w ↦ by
      induction w using inductionOn with
      | add_case w₁ w₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
      | tmul_case t e₂ =>
        induction t using inductionOn with
        | add_case t₁ t₂ h₁ h₂ => simp only [add_tmul, smul_add, map_add, h₁, h₂]
        | tmul_case m e₁ =>
          rw [smul_tmul_ι, smul_tmul_ι, add_tmul, map_add, map_add]
          change tmul (K := K) (((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
              _root_.UniversalEnvelopingAlgebra K L)) • m) (e₁ ⊗ₜ[K] e₂) +
            tmul (K := K) m (⁅x, e₁⁆ ⊗ₜ[K] e₂) + tmul (K := K) m (e₁ ⊗ₜ[K] ⁅x, e₂⁆) =
            ((1 : A) ⊗ₜ[K] (_root_.UniversalEnvelopingAlgebra.ι K x :
              _root_.UniversalEnvelopingAlgebra K L)) • tmul (K := K) m (e₁ ⊗ₜ[K] e₂)
          rw [smul_tmul_ι, TensorProduct.LieModule.lie_tmul_right, tmul_add, add_assoc]) r z }

@[simp]
theorem assocEquiv_tmul
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module K E₁] [LieRingModule L E₁] [LieModule K L E₁]
    [AddCommGroup E₂] [Module K E₂] [LieRingModule L E₂] [LieModule K L E₂]
    (m : M) (e₁ : E₁) (e₂ : E₂) :
    assocEquiv (L := L) (A := A) (tmul (K := K) (tmul (K := K) m e₁) e₂) =
      tmul (K := K) m (e₁ ⊗ₜ[K] e₂) := rfl

end DeformedAction

end DeformedTensor

end LieModule
