module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BPoissonBracket
public import PaperLib.Analysis.MicrolocalRadialPropagation.OperatorAlgebra

/-!
# $\mathrm{b}$-Principal Symbol Calculus and Poisson-Bracket Commutator Law

Constructs the representation-independent $\mathrm{b}$-principal symbol map
`Microlocal.principalSymbol` on $\Psi_{\mathrm{b}}^m(X)$ and establishes all algebraic symbol laws
of the $\mathrm{b}$-calculus:

1. **Iterated multiplier commutators (`adMul`)**: linearity, iterated Leibniz formula, and order
   drop on `bDiffOpSubmodule ρ k`.
2. **Order-$k$ principal symbol (`HasDiffSymbol`, `diffPrincipalSymbol`)**:
   representation-independent characterization via iterated commutators with real smooth test
   functions, uniqueness via `exists_interior_covector_fun` and `exists_interior_bump`, existence
   on $\mathrm{Diff}_{\mathrm{b}}^k(X)$, multiplicativity, and formal-adjoint conjugation.
3. **Poisson-bracket commutator identity**:
   $i\,\sigma_{\mathrm{b}, k_1 + k_2 - 1}([A, B]) =
   \{\sigma_{\mathrm{b}, k_1}(A), \sigma_{\mathrm{b}, k_2}(B)\}_{\mathrm{b}, k_1, k_2}$
   proved inductively from the generator identities in `BPoissonBracket`.
4. **Real-order principal symbol (`principalSymbol`)**: extends `diffPrincipalSymbol` to all
   $m \in \mathbb{R}$ and verifies all seven algebraic $\mathrm{b}$-symbol laws.

## Main declarations

- `Microlocal.adMul`, `Microlocal.HasDiffSymbol`, `Microlocal.diffPrincipalSymbol`.
- `Microlocal.diffPrincipalSymbol_bFormalAdjoint`, `Microlocal.diffPrincipalSymbol_comm`.
- `Microlocal.principalSymbol`, `Microlocal.principalSymbol_id`,
  `Microlocal.principalSymbol_mulOnVanishing`, `Microlocal.principalSymbol_add`,
  `Microlocal.principalSymbol_smul`, `Microlocal.principalSymbol_comp`,
  `Microlocal.principalSymbol_formalAdjoint`, `Microlocal.principalSymbol_comm`.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: principal symbol calculus and
  Poisson-bracket commutator law for `Microlocal.melrose_bCalculus_exists`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace Microlocal

universe u

/-! ### Section 1: Iterated Commutators with Real Multipliers -/

section IteratedCommutator

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Commutator $\mathrm{ad}_{M_f}(A) = [A, M_f]$ with a real smooth multiplier $f$. -/
def adMul (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ :=
  A.comp (mulOnVanishing ρ (ContMDiffMap.ofReal f)) -
    (mulOnVanishing ρ (ContMDiffMap.ofReal f)).comp A

@[simp]
lemma adMul_zero (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) : adMul ρ f 0 = 0 := by
  simp [adMul]

lemma adMul_add (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMul ρ f (A + B) = adMul ρ f A + adMul ρ f B := by
  ext u x
  simp only [adMul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    Submodule.coe_sub, Submodule.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_add,
    Pi.sub_apply, Pi.add_apply]
  ring

lemma adMul_smul (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (c : ℂ)
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMul ρ f (c • A) = c • adMul ρ f A := by
  ext u
  simp only [adMul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_smul, smul_sub]

lemma adMul_comp (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMul ρ f (A.comp B) = A.comp (adMul ρ f B) + (adMul ρ f A).comp B :=
  comm_comp_left A B (mulOnVanishing ρ (ContMDiffMap.ofReal f))

lemma adMul_iter_zero (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    ∀ j : ℕ, (adMul ρ f)^[j] 0 = 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, adMul_zero]

lemma adMul_iter_add (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    ∀ (j : ℕ) (A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ),
      (adMul ρ f)^[j] (A + B) = (adMul ρ f)^[j] A + (adMul ρ f)^[j] B := by
  intro j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro A B
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, adMul_add]

lemma adMul_iter_smul (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    ∀ (j : ℕ) (c : ℂ) (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ),
      (adMul ρ f)^[j] (c • A) = c • (adMul ρ f)^[j] A := by
  intro j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro c A
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, adMul_smul]

lemma adMul_iter_sum (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) {ι : Type*} (s : Finset ι)
    (g : ι → vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) (j : ℕ) :
    (adMul ρ f)^[j] (∑ i ∈ s, g i) = ∑ i ∈ s, (adMul ρ f)^[j] (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adMul_iter_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, adMul_iter_add, ih]

/-- Iterated Leibniz rule for `(adMul ρ f)^[j] (A.comp B)`. -/
lemma adMul_iter_comp (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    ∀ (j : ℕ) (A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ),
      (adMul ρ f)^[j] (A.comp B) =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) • ((adMul ρ f)^[i] A).comp ((adMul ρ f)^[j - i] B) := by
  intro j
  induction j with
  | zero => intro A B; simp
  | succ j ih =>
    intro A B
    rw [Function.iterate_succ_apply', ih, show adMul ρ f _ = _ from by
      have h1 : adMul ρ f (∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℂ) • ((adMul ρ f)^[i] A).comp ((adMul ρ f)^[j - i] B)) =
          ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℂ) • ((((adMul ρ f)^[i] A).comp ((adMul ρ f)^[j - i + 1] B)) +
              (((adMul ρ f)^[i + 1] A).comp ((adMul ρ f)^[j - i] B))) := by
        have hsum := adMul_iter_sum f (Finset.range (j + 1))
          (fun i ↦ (j.choose i : ℂ) • ((adMul ρ f)^[i] A).comp ((adMul ρ f)^[j - i] B)) 1
        simpa [adMul_smul, adMul_comp, Function.iterate_succ_apply'] using hsum
      exact h1]
    simp_rw [smul_add, Finset.sum_add_distrib]
    have hL : ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) • ((adMul ρ f)^[i] A).comp ((adMul ρ f)^[j - i + 1] B) =
        ∑ i ∈ Finset.range (j + 2),
          (j.choose i : ℂ) • ((adMul ρ f)^[i] A).comp ((adMul ρ f)^[j + 1 - i] B) := by
      symm
      rw [Finset.sum_range_succ]
      have hch : j.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j)
      simp only [hch, Nat.cast_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.sub_add_comm hik]
    have hR : ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) • ((adMul ρ f)^[i + 1] A).comp ((adMul ρ f)^[j - i] B) =
        ∑ i ∈ Finset.range (j + 2),
          (if i = 0 then (0 : ℂ) else (j.choose (i - 1) : ℂ)) •
            ((adMul ρ f)^[i] A).comp ((adMul ρ f)^[j + 1 - i] B) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_smul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Nat.add_sub_add_right]
    rw [hL, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.choose_succ_succ, Nat.cast_add, add_comm]

lemma adMul_of_mem_zero (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ 0) : adMul ρ f A = 0 := by
  rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨g, rfl⟩
  exact mulOnVanishing_comm_mulOnVanishing g (ContMDiffMap.ofReal f)

lemma adMul_mem_bDiffOpSubmodule (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    adMul ρ f A ∈ bDiffOpSubmodule ρ (k - 1) := by
  have hneg : adMul ρ f A = -((mulOnVanishing ρ (ContMDiffMap.ofReal f)).comp A -
      A.comp (mulOnVanishing ρ (ContMDiffMap.ofReal f))) := by
    simp [adMul]
  rw [hneg]
  exact Submodule.neg_mem _ (mulOnVanishing_comm_mem_bDiffOpSubmodule _ hA)

lemma adMul_iter_mem_bDiffOpSubmodule (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    ∀ {j k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      A ∈ bDiffOpSubmodule ρ k → (adMul ρ f)^[j] A ∈ bDiffOpSubmodule ρ (k - j) := by
  intro j
  induction j with
  | zero => intro k A hA; simpa using hA
  | succ j ih =>
    intro k A hA
    rw [Function.iterate_succ_apply']
    simpa [Nat.sub_sub] using adMul_mem_bDiffOpSubmodule f (ih hA)

lemma adMul_iter_eq_zero_of_lt (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) {j k : ℕ} (hjk : k < j)
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    (adMul ρ f)^[j] A = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk)
  rw [Nat.add_comm (k + 1) m, Function.iterate_add_apply, Function.iterate_succ_apply']
  have hk0 : (adMul ρ f)^[k] A ∈ bDiffOpSubmodule ρ 0 := by
    simpa using adMul_iter_mem_bDiffOpSubmodule f (j := k) hA
  rw [adMul_of_mem_zero f hk0, adMul_iter_zero]

lemma adMul_iter_comp_of_mem (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) {k₁ k₂ : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k₁) (hB : B ∈ bDiffOpSubmodule ρ k₂) :
    (adMul ρ f)^[k₁ + k₂] (A.comp B) =
      ((k₁ + k₂).choose k₁ : ℂ) •
        (((adMul ρ f)^[k₁] A).comp ((adMul ρ f)^[k₂] B)) := by
  rw [adMul_iter_comp]
  rw [Finset.sum_eq_single k₁]
  · simp
  · intro i _ hne
    by_cases hlt : i < k₁
    · have hgt : k₂ < k₁ + k₂ - i := by omega
      rw [adMul_iter_eq_zero_of_lt f hgt hB, LinearMap.comp_zero, smul_zero]
    · have hgt : k₁ < i := by omega
      rw [adMul_iter_eq_zero_of_lt f hgt hA, LinearMap.zero_comp, smul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

end IteratedCommutator

/-! ### Section 2: Order-$k$ Principal Symbol on $\mathrm{Diff}_{\mathrm{b}}^k(X)$ -/

section DiffPrincipalSymbol

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Representation-independent characterization of the order-$k$ $\mathrm{b}$-principal symbol
of an operator $A$ via iterated commutators with real smooth test functions. -/
def HasDiffSymbol (c : RhoCollar ρ) (k : ℕ)
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)
    (s : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯) : Prop :=
  ∀ (q : UnitTangentBundle n X), 0 < ρ q.proj →
    ∀ (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯),
      (∀ w : TangentSpace (𝓡∂ (n + 1)) q.proj,
        mvfderiv (𝓡∂ (n + 1)) f q.proj (bMap c q.proj w) = ⟪q.toTangent.2, w⟫_ℝ) →
      ∀ u : vanishingToInfiniteOrder ρ,
        (((adMul ρ f)^[k] A) u).1 q.proj =
          (k.factorial : ℂ) * (-Complex.I) ^ k * s q * u.1 q.proj

lemma hasDiffSymbol_unique (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {s₁ s₂ : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯}
    (h₁ : HasDiffSymbol c k A s₁) (h₂ : HasDiffSymbol c k A s₂) : s₁ = s₂ := by
  refine eq_of_eq_on_interior_phase hρ fun q hpos ↦ ?_
  obtain ⟨f, hf⟩ := exists_interior_covector_fun c q hpos
  obtain ⟨u, hu1, _⟩ := exists_interior_bump hρ q.proj hpos isOpen_univ trivial
  have heq := (h₁ q hpos f hf u).symm.trans (h₂ q hpos f hf u)
  rw [hu1.self_of_nhds, mul_one, mul_one] at heq
  have hfac : (k.factorial : ℂ) * (-Complex.I) ^ k ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (pow_ne_zero k (neg_ne_zero.mpr Complex.I_ne_zero))
  exact mul_left_cancel₀ hfac heq

omit [T2Space X] in
lemma hasDiffSymbol_zero (c : RhoCollar ρ) (k : ℕ) :
    HasDiffSymbol c k 0 0 := fun q _ f _ u ↦ by
  rw [adMul_iter_zero]; simp

omit [T2Space X] in
lemma hasDiffSymbol_of_lt (c : RhoCollar ρ) {k j : ℕ} (hkj : k < j)
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    HasDiffSymbol c j A 0 := fun q _ f _ u ↦ by
  rw [adMul_iter_eq_zero_of_lt f hkj hA]; simp

omit [T2Space X] in
lemma hasDiffSymbol_add (c : RhoCollar ρ) {k : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {s₁ s₂ : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯}
    (h₁ : HasDiffSymbol c k A s₁) (h₂ : HasDiffSymbol c k B s₂) :
    HasDiffSymbol c k (A + B) (s₁ + s₂) := fun q hpos f hf u ↦ by
  rw [adMul_iter_add]
  change (((adMul ρ f)^[k] A) u).1 q.proj + (((adMul ρ f)^[k] B) u).1 q.proj =
    (k.factorial : ℂ) * (-Complex.I) ^ k * (s₁ q + s₂ q) * u.1 q.proj
  rw [h₁ q hpos f hf u, h₂ q hpos f hf u]
  ring

omit [T2Space X] in
lemma hasDiffSymbol_smul (c : RhoCollar ρ) {k : ℕ} (a : ℂ)
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {s : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : HasDiffSymbol c k A s) :
    HasDiffSymbol c k (a • A) (a • s) := fun q hpos f hf u ↦ by
  rw [adMul_iter_smul]
  simp only [LinearMap.smul_apply, Submodule.coe_smul_of_tower, ContMDiffMap.complex_smul_apply,
    h q hpos f hf u]
  ring

omit [T2Space X] in
lemma hasDiffSymbol_mulOnVanishing (c : RhoCollar ρ)
    (g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    HasDiffSymbol c 0 (mulOnVanishing ρ g) (g.comp UnitTangentBundle.baseProj) :=
  fun q _ _ _ u ↦ by
    simp only [Function.iterate_zero, id_eq, mulOnVanishing_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply, Nat.factorial_zero, Nat.cast_one, pow_zero, ContMDiffMap.comp_apply,
      UnitTangentBundle.baseProj_apply]
    ring

lemma hasDiffSymbol_bVectorFieldOnVanishing (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    HasDiffSymbol c 1 (bVectorFieldOnVanishing ρ V hV) (bVectorFieldSymbol c hρ V hV) := by
  intro q _ f hf u
  have had : adMul ρ f (bVectorFieldOnVanishing ρ V hV) =
      mulOnVanishing ρ (V (ContMDiffMap.ofReal f)) :=
    bVectorFieldOnVanishing_comm_mulOnVanishing ρ V hV (ContMDiffMap.ofReal f)
  rw [Function.iterate_one, had]
  simp only [mulOnVanishing_apply, ContMDiffMap.coe_mul, Pi.mul_apply, Nat.factorial_one,
    Nat.cast_one, pow_one]
  have hreal : ∀ (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
      (hδ : IsRealBVectorField ρ δ),
      δ f q.proj = ⟪q.toTangent.2, realBVectorFieldSection c hρ δ hδ q.proj⟫_ℝ := fun δ hδ ↦ by
    rw [← mvfderiv_realDerivationVectorField, ← bMap_realBVectorFieldSection c hρ δ hδ q.proj, hf]
  have hV_val : V (ContMDiffMap.ofReal f) q.proj =
      ((V.re f q.proj : ℝ) : ℂ) + Complex.I * ((V.im f q.proj : ℝ) : ℂ) := by
    rw [← Complex.re_add_im (V (ContMDiffMap.ofReal f) q.proj)]
    simp [Derivation.re_apply, Derivation.im_apply, ContMDiffMap.re_apply, ContMDiffMap.im_apply,
      mul_comm]
  rw [hV_val, hreal V.re (isRealBVectorField_re hV), hreal V.im (isRealBVectorField_im hV),
    bVectorFieldSymbol_apply, realBVectorFieldSymbol_apply, realBVectorFieldSymbol_apply]
  ring_nf
  simp [Complex.I_sq]

omit [T2Space X] in
lemma hasDiffSymbol_comp (c : RhoCollar ρ) {k₁ k₂ : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {s₁ s₂ : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : A ∈ bDiffOpSubmodule ρ k₁) (hB : B ∈ bDiffOpSubmodule ρ k₂)
    (hs₁ : HasDiffSymbol c k₁ A s₁) (hs₂ : HasDiffSymbol c k₂ B s₂) :
    HasDiffSymbol c (k₁ + k₂) (A.comp B) (s₁ * s₂) := by
  intro q hpos f hf u
  rw [adMul_iter_comp_of_mem f hA hB]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_smul_of_tower,
    ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    hs₁ q hpos f hf (((adMul ρ f)^[k₂] B) u), hs₂ q hpos f hf u]
  have hch : ((k₁ + k₂).choose k₁ : ℂ) * (k₁.factorial : ℂ) * (k₂.factorial : ℂ) =
      ((k₁ + k₂).factorial : ℂ) := by
    exact_mod_cast (by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k₁ k₂))
  rw [pow_add]
  calc ((k₁ + k₂).choose k₁ : ℂ) * ((k₁.factorial : ℂ) * (-Complex.I) ^ k₁ * s₁ q *
        ((k₂.factorial : ℂ) * (-Complex.I) ^ k₂ * s₂ q * u.1 q.proj))
      = (((k₁ + k₂).choose k₁ : ℂ) * (k₁.factorial : ℂ) * (k₂.factorial : ℂ)) *
          ((-Complex.I) ^ k₁ * (-Complex.I) ^ k₂) * (s₁ q * s₂ q) * u.1 q.proj := by ring
    _ = ((k₁ + k₂).factorial : ℂ) * ((-Complex.I) ^ k₁ * (-Complex.I) ^ k₂) *
          (s₁ q * s₂ q) * u.1 q.proj := by rw [hch]

/-- Every operator in $\mathrm{Diff}_{\mathrm{b}}^k(X)$ admits an order-$k$ smooth principal
symbol on ${}^{\mathrm{b}}S^* X$. -/
lemma exists_hasDiffSymbol (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) :
    ∀ {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      A ∈ bDiffOpSubmodule ρ k →
      ∃ s : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯,
        HasDiffSymbol c k A s := by
  intro k
  induction k with
  | zero =>
    intro A hA
    rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨g, rfl⟩
    exact ⟨g.comp UnitTangentBundle.baseProj, hasDiffSymbol_mulOnVanishing c g⟩
  | succ k ih =>
    intro A hA
    refine bDiffOpSubmodule_succ_induction
      (p := fun P ↦ ∃ s, HasDiffSymbol c (k + 1) P s) ?_ ?_ ?_ ?_ ?_ hA
    · intro P hP
      exact ⟨0, hasDiffSymbol_of_lt c (Nat.lt_succ_self k) hP⟩
    · intro V hV R hR
      rcases ih hR with ⟨sR, hsR⟩
      have hcomp := hasDiffSymbol_comp c
        (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR
        (hasDiffSymbol_bVectorFieldOnVanishing c hρ V hV) hsR
      rw [Nat.add_comm 1 k] at hcomp
      exact ⟨bVectorFieldSymbol c hρ V hV * sR, hcomp⟩
    · exact ⟨0, hasDiffSymbol_zero c (k + 1)⟩
    · rintro _ _ _ _ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
      exact ⟨s₁ + s₂, hasDiffSymbol_add c h₁ h₂⟩
    · rintro a _ _ ⟨s, hs⟩
      exact ⟨a • s, hasDiffSymbol_smul c a hs⟩

/-- Order-$k$ $\mathrm{b}$-principal symbol of an operator on $\dot{C}^\infty(X; \mathbb{C})$. -/
def diffPrincipalSymbol (c : RhoCollar ρ) (k : ℕ)
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let _ : Decidable (∃ s, HasDiffSymbol c k A s) := Classical.propDecidable _
  if h : ∃ s, HasDiffSymbol c k A s then h.choose else 0

lemma diffPrincipalSymbol_eq_of_hasDiffSymbol (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {s : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : HasDiffSymbol c k A s) :
    diffPrincipalSymbol c k A = s := by
  have hex : ∃ s', HasDiffSymbol c k A s' := ⟨s, h⟩
  simp only [diffPrincipalSymbol, hex, ↓reduceDIte]
  exact hasDiffSymbol_unique c hρ hex.choose_spec h

lemma hasDiffSymbol_diffPrincipalSymbol (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    HasDiffSymbol c k A (diffPrincipalSymbol c k A) := by
  rcases exists_hasDiffSymbol c hρ hA with ⟨s, hs⟩
  rwa [diffPrincipalSymbol_eq_of_hasDiffSymbol c hρ hs]

lemma diffPrincipalSymbol_zero (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) (k : ℕ) :
    diffPrincipalSymbol c k 0 = 0 :=
  diffPrincipalSymbol_eq_of_hasDiffSymbol c hρ (hasDiffSymbol_zero c k)

lemma diffPrincipalSymbol_of_lt (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    {k j : ℕ} (hkj : k < j)
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    diffPrincipalSymbol c j A = 0 :=
  diffPrincipalSymbol_eq_of_hasDiffSymbol c hρ (hasDiffSymbol_of_lt c hkj hA)

lemma diffPrincipalSymbol_mulOnVanishing (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    diffPrincipalSymbol c 0 (mulOnVanishing ρ g) = g.comp UnitTangentBundle.baseProj :=
  diffPrincipalSymbol_eq_of_hasDiffSymbol c hρ (hasDiffSymbol_mulOnVanishing c g)

lemma diffPrincipalSymbol_id (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) :
    diffPrincipalSymbol c 0 LinearMap.id = 1 := by
  rw [← mulOnVanishing_one ρ, diffPrincipalSymbol_mulOnVanishing c hρ]
  ext q; rfl

lemma diffPrincipalSymbol_bVectorFieldOnVanishing (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    diffPrincipalSymbol c 1 (bVectorFieldOnVanishing ρ V hV) = bVectorFieldSymbol c hρ V hV :=
  diffPrincipalSymbol_eq_of_hasDiffSymbol c hρ
    (hasDiffSymbol_bVectorFieldOnVanishing c hρ V hV)

lemma diffPrincipalSymbol_add (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (hB : B ∈ bDiffOpSubmodule ρ k) :
    diffPrincipalSymbol c k (A + B) = diffPrincipalSymbol c k A + diffPrincipalSymbol c k B :=
  diffPrincipalSymbol_eq_of_hasDiffSymbol c hρ
    (hasDiffSymbol_add c (hasDiffSymbol_diffPrincipalSymbol c hρ hA)
      (hasDiffSymbol_diffPrincipalSymbol c hρ hB))

lemma diffPrincipalSymbol_smul (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    (a : ℂ) {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    diffPrincipalSymbol c k (a • A) = a • diffPrincipalSymbol c k A :=
  diffPrincipalSymbol_eq_of_hasDiffSymbol c hρ
    (hasDiffSymbol_smul c a (hasDiffSymbol_diffPrincipalSymbol c hρ hA))

lemma diffPrincipalSymbol_neg (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) :
    diffPrincipalSymbol c k (-A) = -diffPrincipalSymbol c k A := by
  simpa using diffPrincipalSymbol_smul c hρ (-1 : ℂ) hA

lemma diffPrincipalSymbol_sub (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (hB : B ∈ bDiffOpSubmodule ρ k) :
    diffPrincipalSymbol c k (A - B) = diffPrincipalSymbol c k A - diffPrincipalSymbol c k B := by
  rw [sub_eq_add_neg, diffPrincipalSymbol_add c hρ hA (Submodule.neg_mem _ hB),
    diffPrincipalSymbol_neg c hρ hB, ← sub_eq_add_neg]

lemma diffPrincipalSymbol_comp (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {k₁ k₂ : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k₁) (hB : B ∈ bDiffOpSubmodule ρ k₂) :
    diffPrincipalSymbol c (k₁ + k₂) (A.comp B) =
      diffPrincipalSymbol c k₁ A * diffPrincipalSymbol c k₂ B :=
  diffPrincipalSymbol_eq_of_hasDiffSymbol c hρ
    (hasDiffSymbol_comp c hA hB (hasDiffSymbol_diffPrincipalSymbol c hρ hA)
      (hasDiffSymbol_diffPrincipalSymbol c hρ hB))

lemma bVectorFieldSymbol_conjBVectorField (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    bVectorFieldSymbol c hρ (conjBVectorField V) (isBVectorField_conjBVectorField hV) =
      ContMDiffMap.conj (bVectorFieldSymbol c hρ V hV) := by
  refine eq_of_eq_on_interior_phase hρ fun q hpos ↦ ?_
  have hre : realBVectorFieldSection c hρ (conjBVectorField V).re
      (isRealBVectorField_re (isBVectorField_conjBVectorField hV)) q.proj =
      -realBVectorFieldSection c hρ V.re (isRealBVectorField_re hV) q.proj := by
    rw [realBVectorFieldSection_eq_bMapInv c hρ _ _ hpos,
      realBVectorFieldSection_eq_bMapInv c hρ _ _ hpos, conjBVectorField_re, ← map_neg]
    congr 1
    apply (boundaryPointDerivationEquivTangentSpace q.proj).symm.injective
    rw [map_neg]
    change (boundaryPointDerivationEquivTangentSpace q.proj).symm
        (boundaryPointDerivationEquivTangentSpace q.proj (Derivation.evalAt q.proj (-V.re))) =
      -(boundaryPointDerivationEquivTangentSpace q.proj).symm
        (boundaryPointDerivationEquivTangentSpace q.proj (Derivation.evalAt q.proj V.re))
    simp only [LinearEquiv.symm_apply_apply]
    ext f
    rfl
  have him : realBVectorFieldSection c hρ (conjBVectorField V).im
      (isRealBVectorField_im (isBVectorField_conjBVectorField hV)) q.proj =
      realBVectorFieldSection c hρ V.im (isRealBVectorField_im hV) q.proj := by
    rw [realBVectorFieldSection_eq_bMapInv c hρ _ _ hpos,
      realBVectorFieldSection_eq_bMapInv c hρ _ _ hpos, conjBVectorField_im]
  rw [bVectorFieldSymbol_apply, ContMDiffMap.conj_apply, bVectorFieldSymbol_apply,
    realBVectorFieldSymbol_apply, realBVectorFieldSymbol_apply,
    realBVectorFieldSymbol_apply, realBVectorFieldSymbol_apply, hre, him]
  simp only [inner_neg_right, Complex.ofReal_neg, mul_neg, Complex.star_def, map_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  ring

theorem diffPrincipalSymbol_bFormalAdjoint [SecondCountableTopology X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) :
    ∀ {k : ℕ} {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      A ∈ bDiffOpSubmodule ρ k →
      diffPrincipalSymbol c k (bFormalAdjoint hρ A) =
        ContMDiffMap.conj (diffPrincipalSymbol c k A) := by
  intro k
  induction k with
  | zero =>
    intro A hA
    rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
    rw [bFormalAdjoint_mulOnVanishing, diffPrincipalSymbol_mulOnVanishing c hρ,
      diffPrincipalSymbol_mulOnVanishing c hρ]
    ext q; simp
  | succ k ih =>
    intro A hA
    refine bDiffOpSubmodule_succ_induction
      (p := fun P ↦ diffPrincipalSymbol c (k + 1) (bFormalAdjoint hρ P) =
        ContMDiffMap.conj (diffPrincipalSymbol c (k + 1) P))
      ?_ ?_ ?_ ?_ ?_ hA
    · intro P hP
      rw [diffPrincipalSymbol_of_lt c hρ (Nat.lt_succ_self k) hP,
        diffPrincipalSymbol_of_lt c hρ (Nat.lt_succ_self k)
          (bFormalAdjoint_mem_bDiffOpSubmodule hρ hP)]
      ext q; simp
    · intro V hV R hR
      have hV1 := bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV
      rw [bFormalAdjoint_comp_of_mem_bDiffOpSubmodule hρ hV1 hR,
        bFormalAdjoint_bVectorFieldOnVanishing,
        diffPrincipalSymbol_comp c hρ (bFormalAdjoint_mem_bDiffOpSubmodule hρ hR)
          (bVectorFieldFormalAdjoint_mem_bDiffOpSubmodule V hV)]
      have hstep : diffPrincipalSymbol c (k + 1) ((bVectorFieldOnVanishing ρ V hV).comp R) =
          bVectorFieldSymbol c hρ V hV * diffPrincipalSymbol c k R := by
        simpa [Nat.add_comm, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ] using
          diffPrincipalSymbol_comp c hρ hV1 hR
      have hVadj : diffPrincipalSymbol c 1 (bVectorFieldFormalAdjoint V hV) =
          ContMDiffMap.conj (bVectorFieldSymbol c hρ V hV) := by
        rw [bVectorFieldFormalAdjoint_def, diffPrincipalSymbol_sub c hρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ _ (isBVectorField_conjBVectorField hV))
          (bDiffOpSubmodule_mono ρ (Nat.zero_le 1) (mulOnVanishing_mem_bDiffOpSubmodule ρ _)),
          diffPrincipalSymbol_bVectorFieldOnVanishing c hρ,
          diffPrincipalSymbol_of_lt c hρ Nat.zero_lt_one (mulOnVanishing_mem_bDiffOpSubmodule ρ _),
          sub_zero, bVectorFieldSymbol_conjBVectorField c hρ V hV]
      rw [ih hR, hVadj, hstep, map_mul, mul_comm (ContMDiffMap.conj (diffPrincipalSymbol c k R))]
    · rw [map_zero, diffPrincipalSymbol_zero c hρ]
      ext q; simp
    · intro P₁ P₂ hP₁ hP₂ h₁ h₂
      rw [map_add, diffPrincipalSymbol_add c hρ (bFormalAdjoint_mem_bDiffOpSubmodule hρ hP₁)
        (bFormalAdjoint_mem_bDiffOpSubmodule hρ hP₂), diffPrincipalSymbol_add c hρ hP₁ hP₂,
        h₁, h₂, map_add]
    · intro a P hP h₁
      rw [LinearMap.map_smulₛₗ,
        diffPrincipalSymbol_smul c hρ _ (bFormalAdjoint_mem_bDiffOpSubmodule hρ hP),
        diffPrincipalSymbol_smul c hρ a hP, h₁]
      ext q; simp

/-! ### Section 3: Commutator Principal Symbol and Poisson Bracket -/

private lemma diffPrincipalSymbol_comm_mul_left (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∀ {k : ℕ} {B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      B ∈ bDiffOpSubmodule ρ (k + 1) →
      Complex.I • diffPrincipalSymbol c k
          ((mulOnVanishing ρ f).comp B - B.comp (mulOnVanishing ρ f)) =
        bPoissonBracket c hρ 0 (k + 1)
          (f.comp UnitTangentBundle.baseProj) (diffPrincipalSymbol c (k + 1) B) := by
  intro k
  induction k with
  | zero =>
    intro B hB
    rw [Nat.cast_zero, zero_add]
    refine bDiffOpSubmodule_succ_induction
      (p := fun Q ↦ Complex.I • diffPrincipalSymbol c 0
          ((mulOnVanishing ρ f).comp Q - Q.comp (mulOnVanishing ρ f)) =
        bPoissonBracket c hρ 0 1
          (f.comp UnitTangentBundle.baseProj) (diffPrincipalSymbol c 1 Q))
      ?_ ?_ ?_ ?_ ?_ hB
    · intro Q hQ
      rcases bDiffOpSubmodule_zero_iff.mp hQ with ⟨g, rfl⟩
      rw [mulOnVanishing_comm_mulOnVanishing, diffPrincipalSymbol_zero c hρ, smul_zero,
        diffPrincipalSymbol_of_lt c hρ Nat.zero_lt_one (mulOnVanishing_mem_bDiffOpSubmodule ρ g),
        bPoissonBracket_zero_right]
    · intro V hV R hR
      rcases bDiffOpSubmodule_zero_iff.mp hR with ⟨g, rfl⟩
      have hcomm : (mulOnVanishing ρ f).comp ((bVectorFieldOnVanishing ρ V hV).comp
            (mulOnVanishing ρ g)) -
          ((bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ g)).comp
            (mulOnVanishing ρ f) =
          -(mulOnVanishing ρ (V f * g)) := by
        rw [comm_comp_right, mulOnVanishing_comm_mulOnVanishing, LinearMap.comp_zero, zero_add,
          show (mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ V hV) -
            (bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ f) =
            -mulOnVanishing ρ (V f) from by
              rw [← bVectorFieldOnVanishing_comm_mulOnVanishing ρ V hV f, neg_sub],
          LinearMap.neg_comp, ← mulOnVanishing_mul]
      rw [hcomm, diffPrincipalSymbol_neg c hρ (mulOnVanishing_mem_bDiffOpSubmodule ρ _),
        diffPrincipalSymbol_mulOnVanishing c hρ]
      have hsym : diffPrincipalSymbol c 1
          ((bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ g)) =
          bVectorFieldSymbol c hρ V hV * (g.comp UnitTangentBundle.baseProj) := by
        simpa [Nat.add_comm, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ,
          diffPrincipalSymbol_mulOnVanishing c hρ] using diffPrincipalSymbol_comp c hρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV)
          (mulOnVanishing_mem_bDiffOpSubmodule ρ g)
      rw [hsym, show (1 : ℝ) = 1 + 0 by ring, bPoissonBracket_mul_right,
        bPoissonBracket_pullback_pullback, mul_zero, zero_add,
        bPoissonBracket_skew, bPoissonBracket_bVectorFieldSymbol_pullback]
      ext q
      simp only [ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul,
        ContMDiffMap.comp_apply, Pi.neg_apply, Pi.mul_apply, UnitTangentBundle.baseProj_apply]
      ring
    · simp [diffPrincipalSymbol_zero c hρ]
    · intro Q₁ Q₂ hQ₁ hQ₂ h₁ h₂
      have hsub : (mulOnVanishing ρ f).comp (Q₁ + Q₂) - (Q₁ + Q₂).comp (mulOnVanishing ρ f) =
          ((mulOnVanishing ρ f).comp Q₁ - Q₁.comp (mulOnVanishing ρ f)) +
          ((mulOnVanishing ρ f).comp Q₂ - Q₂.comp (mulOnVanishing ρ f)) := by
        ext u; simp; abel
      rw [hsub, diffPrincipalSymbol_add c hρ (mulOnVanishing_comm_mem_bDiffOpSubmodule f hQ₁)
        (mulOnVanishing_comm_mem_bDiffOpSubmodule f hQ₂), smul_add, h₁, h₂,
        diffPrincipalSymbol_add c hρ hQ₁ hQ₂, bPoissonBracket_add_right]
    · intro a Q hQ h₁
      have hsub : (mulOnVanishing ρ f).comp (a • Q) - (a • Q).comp (mulOnVanishing ρ f) =
          a • ((mulOnVanishing ρ f).comp Q - Q.comp (mulOnVanishing ρ f)) := by
        ext u; simp [smul_sub]
      rw [hsub, diffPrincipalSymbol_smul c hρ a (mulOnVanishing_comm_mem_bDiffOpSubmodule f hQ),
        smul_comm, h₁, diffPrincipalSymbol_smul c hρ a hQ, bPoissonBracket_smul_right]
  | succ k ih =>
    intro B hB
    refine bDiffOpSubmodule_succ_induction
      (p := fun Q ↦ Complex.I • diffPrincipalSymbol c (k + 1)
          ((mulOnVanishing ρ f).comp Q - Q.comp (mulOnVanishing ρ f)) =
        bPoissonBracket c hρ 0 ((k + 1 : ℕ) + 1)
          (f.comp UnitTangentBundle.baseProj) (diffPrincipalSymbol c (k + 2) Q))
      ?_ ?_ ?_ ?_ ?_ hB
    · intro Q hQ
      rw [diffPrincipalSymbol_of_lt c hρ (Nat.lt_succ_self (k + 1)) hQ,
        bPoissonBracket_zero_right,
        diffPrincipalSymbol_of_lt c hρ (Nat.lt_succ_self k)
          (mulOnVanishing_comm_mem_bDiffOpSubmodule f hQ), smul_zero]
    · intro V hV R hR
      rw [comm_comp_right]
      have hVR : (mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ V hV) -
          (bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ f) =
          -mulOnVanishing ρ (V f) := by
        rw [← bVectorFieldOnVanishing_comm_mulOnVanishing ρ V hV f, neg_sub]
      have hRcomm := mulOnVanishing_comm_mem_bDiffOpSubmodule f hR
      have h1mem : (bVectorFieldOnVanishing ρ V hV).comp
          ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f)) ∈
          bDiffOpSubmodule ρ (k + 1) := by
        simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hRcomm
      have h2mem : ((mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ V hV) -
          (bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ f)).comp R ∈
          bDiffOpSubmodule ρ (k + 1) := by
        rw [hVR, LinearMap.neg_comp]
        exact Submodule.neg_mem _ (by
          simpa using comp_mem_bDiffOpSubmodule ρ (mulOnVanishing_mem_bDiffOpSubmodule ρ (V f)) hR)
      rw [diffPrincipalSymbol_add c hρ h1mem h2mem, smul_add]
      have hs1 : diffPrincipalSymbol c (k + 1)
          ((bVectorFieldOnVanishing ρ V hV).comp
            ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f))) =
          bVectorFieldSymbol c hρ V hV *
            diffPrincipalSymbol c k
              ((mulOnVanishing ρ f).comp R - R.comp (mulOnVanishing ρ f)) := by
        simpa [Nat.add_comm, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ] using
          diffPrincipalSymbol_comp c hρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hRcomm
      have hs2 : diffPrincipalSymbol c (k + 1)
          (((mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ V hV) -
            (bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ f)).comp R) =
          -((V f).comp UnitTangentBundle.baseProj) * diffPrincipalSymbol c (k + 1) R := by
        rw [hVR, LinearMap.neg_comp, diffPrincipalSymbol_neg c hρ (by
          simpa using comp_mem_bDiffOpSubmodule ρ
            (mulOnVanishing_mem_bDiffOpSubmodule ρ (V f)) hR)]
        have hcomp := diffPrincipalSymbol_comp c hρ
          (mulOnVanishing_mem_bDiffOpSubmodule ρ (V f)) hR
        rw [zero_add, diffPrincipalSymbol_mulOnVanishing c hρ] at hcomp
        rw [hcomp, neg_mul]
      have hsym : diffPrincipalSymbol c (k + 2) ((bVectorFieldOnVanishing ρ V hV).comp R) =
          bVectorFieldSymbol c hρ V hV * diffPrincipalSymbol c (k + 1) R := by
        have hstep := diffPrincipalSymbol_comp c hρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR
        rw [show 1 + (k + 1) = k + 2 by omega, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ]
          at hstep
        exact hstep
      rw [hs1, hs2, hsym, show ((k + 1 : ℕ) + 1 : ℝ) = 1 + ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        bPoissonBracket_mul_right, ← mul_smul_comm, ih hR, bPoissonBracket_skew c hρ 0 1,
        bPoissonBracket_bVectorFieldSymbol_pullback]
      ext q
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_neg,
        ContMDiffMap.complex_smul_apply, ContMDiffMap.comp_apply, Pi.add_apply, Pi.mul_apply,
        Pi.neg_apply, UnitTangentBundle.baseProj_apply, Nat.cast_add, Nat.cast_one]
      ring
    · simp [diffPrincipalSymbol_zero c hρ]
    · intro Q₁ Q₂ hQ₁ hQ₂ h₁ h₂
      have hsub : (mulOnVanishing ρ f).comp (Q₁ + Q₂) - (Q₁ + Q₂).comp (mulOnVanishing ρ f) =
          ((mulOnVanishing ρ f).comp Q₁ - Q₁.comp (mulOnVanishing ρ f)) +
          ((mulOnVanishing ρ f).comp Q₂ - Q₂.comp (mulOnVanishing ρ f)) := by
        ext u; simp; abel
      have hm1 : (mulOnVanishing ρ f).comp Q₁ - Q₁.comp (mulOnVanishing ρ f) ∈
          bDiffOpSubmodule ρ (k + 1) := by
        simpa using mulOnVanishing_comm_mem_bDiffOpSubmodule f hQ₁
      have hm2 : (mulOnVanishing ρ f).comp Q₂ - Q₂.comp (mulOnVanishing ρ f) ∈
          bDiffOpSubmodule ρ (k + 1) := by
        simpa using mulOnVanishing_comm_mem_bDiffOpSubmodule f hQ₂
      rw [hsub, diffPrincipalSymbol_add c hρ hm1 hm2, smul_add, h₁, h₂,
        diffPrincipalSymbol_add c hρ hQ₁ hQ₂, bPoissonBracket_add_right]
    · intro a Q hQ h₁
      have hsub : (mulOnVanishing ρ f).comp (a • Q) - (a • Q).comp (mulOnVanishing ρ f) =
          a • ((mulOnVanishing ρ f).comp Q - Q.comp (mulOnVanishing ρ f)) := by
        ext u; simp [smul_sub]
      have hm : (mulOnVanishing ρ f).comp Q - Q.comp (mulOnVanishing ρ f) ∈
          bDiffOpSubmodule ρ (k + 1) := by
        simpa using mulOnVanishing_comm_mem_bDiffOpSubmodule f hQ
      rw [hsub, diffPrincipalSymbol_smul c hρ a hm,
        smul_comm, h₁, diffPrincipalSymbol_smul c hρ a hQ, bPoissonBracket_smul_right]

private lemma diffPrincipalSymbol_comm_bVectorField_left (c : RhoCollar ρ)
    (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    ∀ {k : ℕ} {B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      B ∈ bDiffOpSubmodule ρ k →
      Complex.I • diffPrincipalSymbol c k
          ((bVectorFieldOnVanishing ρ V hV).comp B - B.comp (bVectorFieldOnVanishing ρ V hV)) =
        bPoissonBracket c hρ 1 k (bVectorFieldSymbol c hρ V hV) (diffPrincipalSymbol c k B) := by
  intro k
  induction k with
  | zero =>
    intro B hB
    rcases bDiffOpSubmodule_zero_iff.mp hB with ⟨g, rfl⟩
    rw [bVectorFieldOnVanishing_comm_mulOnVanishing, diffPrincipalSymbol_mulOnVanishing c hρ,
      diffPrincipalSymbol_mulOnVanishing c hρ, Nat.cast_zero,
      bPoissonBracket_bVectorFieldSymbol_pullback]
    ext q
    simp
  | succ k ih =>
    intro B hB
    refine bDiffOpSubmodule_succ_induction
      (p := fun Q ↦ Complex.I • diffPrincipalSymbol c (k + 1)
          ((bVectorFieldOnVanishing ρ V hV).comp Q - Q.comp (bVectorFieldOnVanishing ρ V hV)) =
        bPoissonBracket c hρ 1 (k + 1 : ℕ)
          (bVectorFieldSymbol c hρ V hV) (diffPrincipalSymbol c (k + 1) Q))
      ?_ ?_ ?_ ?_ ?_ hB
    · intro Q hQ
      rw [diffPrincipalSymbol_of_lt c hρ (Nat.lt_succ_self k) hQ,
        bPoissonBracket_zero_right,
        diffPrincipalSymbol_of_lt c hρ (Nat.lt_succ_self k)
          (bVectorField_comm_mem_bDiffOpSubmodule V hV hQ), smul_zero]
    · intro W hW R hR
      rw [comm_comp_right, bVectorFieldOnVanishing_comm_bVectorFieldOnVanishing]
      have h1mem : (bVectorFieldOnVanishing ρ W hW).comp
          ((bVectorFieldOnVanishing ρ V hV).comp R - R.comp (bVectorFieldOnVanishing ρ V hV)) ∈
          bDiffOpSubmodule ρ (k + 1) := by
        simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ W hW)
          (bVectorField_comm_mem_bDiffOpSubmodule V hV hR)
      have h2mem : (bVectorFieldOnVanishing ρ ⁅V, W⁆ (isBVectorField_lie hV hW)).comp R ∈
          bDiffOpSubmodule ρ (k + 1) := by
        simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ
          (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ ⁅V, W⁆ (isBVectorField_lie hV hW)) hR
      rw [diffPrincipalSymbol_add c hρ h1mem h2mem, smul_add]
      have hs1 : diffPrincipalSymbol c (k + 1)
          ((bVectorFieldOnVanishing ρ W hW).comp
            ((bVectorFieldOnVanishing ρ V hV).comp R -
              R.comp (bVectorFieldOnVanishing ρ V hV))) =
          bVectorFieldSymbol c hρ W hW *
            diffPrincipalSymbol c k
              ((bVectorFieldOnVanishing ρ V hV).comp R -
                R.comp (bVectorFieldOnVanishing ρ V hV)) := by
        simpa [Nat.add_comm, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ] using
          diffPrincipalSymbol_comp c hρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ W hW)
            (bVectorField_comm_mem_bDiffOpSubmodule V hV hR)
      have hs2 : diffPrincipalSymbol c (k + 1)
          ((bVectorFieldOnVanishing ρ ⁅V, W⁆ (isBVectorField_lie hV hW)).comp R) =
          bVectorFieldSymbol c hρ ⁅V, W⁆ (isBVectorField_lie hV hW) *
            diffPrincipalSymbol c k R := by
        simpa [Nat.add_comm, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ] using
          diffPrincipalSymbol_comp c hρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ ⁅V, W⁆ (isBVectorField_lie hV hW)) hR
      have hsym : diffPrincipalSymbol c (k + 1) ((bVectorFieldOnVanishing ρ W hW).comp R) =
          bVectorFieldSymbol c hρ W hW * diffPrincipalSymbol c k R := by
        simpa [Nat.add_comm, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ] using
          diffPrincipalSymbol_comp c hρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ W hW) hR
      rw [hs1, hs2, hsym, show ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) by push_cast; ring,
        bPoissonBracket_mul_right, ← mul_smul_comm, ih hR, ← smul_mul_assoc,
        ← bPoissonBracket_bVectorFieldSymbol_bVectorFieldSymbol c hρ V W hV hW,
        mul_comm (bPoissonBracket c hρ 1 1 _ _)]
    · simp [diffPrincipalSymbol_zero c hρ]
    · intro Q₁ Q₂ hQ₁ hQ₂ h₁ h₂
      have hsub : (bVectorFieldOnVanishing ρ V hV).comp (Q₁ + Q₂) -
          (Q₁ + Q₂).comp (bVectorFieldOnVanishing ρ V hV) =
          ((bVectorFieldOnVanishing ρ V hV).comp Q₁ -
            Q₁.comp (bVectorFieldOnVanishing ρ V hV)) +
          ((bVectorFieldOnVanishing ρ V hV).comp Q₂ -
            Q₂.comp (bVectorFieldOnVanishing ρ V hV)) := by
        ext u; simp; abel
      rw [hsub, diffPrincipalSymbol_add c hρ (bVectorField_comm_mem_bDiffOpSubmodule V hV hQ₁)
        (bVectorField_comm_mem_bDiffOpSubmodule V hV hQ₂), smul_add, h₁, h₂,
        diffPrincipalSymbol_add c hρ hQ₁ hQ₂, bPoissonBracket_add_right]
    · intro a Q hQ h₁
      have hsub : (bVectorFieldOnVanishing ρ V hV).comp (a • Q) -
          (a • Q).comp (bVectorFieldOnVanishing ρ V hV) =
          a • ((bVectorFieldOnVanishing ρ V hV).comp Q -
            Q.comp (bVectorFieldOnVanishing ρ V hV)) := by
        ext u; simp [smul_sub]
      rw [hsub, diffPrincipalSymbol_smul c hρ a (bVectorField_comm_mem_bDiffOpSubmodule V hV hQ),
        smul_comm, h₁, diffPrincipalSymbol_smul c hρ a hQ, bPoissonBracket_smul_right]

/-- Principal symbol commutator law on $\mathrm{Diff}_{\mathrm{b}}^\bullet(X)$:
$i\,\sigma_{\mathrm{b}, k_1 + k_2 - 1}([A, B]) =
\{\sigma_{\mathrm{b}, k_1}(A), \sigma_{\mathrm{b}, k_2}(B)\}_{\mathrm{b}, k_1, k_2}$. -/
theorem diffPrincipalSymbol_comm (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) :
    ∀ {k₁ k₂ : ℕ} {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      A ∈ bDiffOpSubmodule ρ k₁ → B ∈ bDiffOpSubmodule ρ k₂ → 1 ≤ k₁ + k₂ →
      Complex.I • diffPrincipalSymbol c (k₁ + k₂ - 1) (A.comp B - B.comp A) =
        bPoissonBracket c hρ k₁ k₂
          (diffPrincipalSymbol c k₁ A) (diffPrincipalSymbol c k₂ B) := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ A B hA hB hk
    rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simpa [diffPrincipalSymbol_mulOnVanishing c hρ] using
        diffPrincipalSymbol_comm_mul_left c hρ f hB
  | succ k₁ ih =>
    intro k₂ A B hA hB _
    have hsub_eq : k₁ + 1 + k₂ - 1 = k₁ + k₂ := by omega
    rw [hsub_eq]
    refine bDiffOpSubmodule_succ_induction
      (p := fun P ↦ Complex.I • diffPrincipalSymbol c (k₁ + k₂) (P.comp B - B.comp P) =
        bPoissonBracket c hρ (k₁ + 1 : ℕ) k₂
          (diffPrincipalSymbol c (k₁ + 1) P) (diffPrincipalSymbol c k₂ B))
      ?_ ?_ ?_ ?_ ?_ hA
    · intro P hP
      rw [diffPrincipalSymbol_of_lt c hρ (Nat.lt_succ_self k₁) hP, bPoissonBracket_zero_left]
      by_cases h0 : k₁ + k₂ = 0
      · have hk1 : k₁ = 0 := by omega
        have hk2 : k₂ = 0 := by omega
        subst hk1; subst hk2
        rcases bDiffOpSubmodule_zero_iff.mp hP with ⟨f, rfl⟩
        rcases bDiffOpSubmodule_zero_iff.mp hB with ⟨g, rfl⟩
        rw [mulOnVanishing_comm_mulOnVanishing, diffPrincipalSymbol_zero c hρ, smul_zero]
      · have hlt : k₁ + k₂ - 1 < k₁ + k₂ := by omega
        rw [diffPrincipalSymbol_of_lt c hρ hlt (comm_mem_bDiffOpSubmodule hP hB), smul_zero]
    · intro V hV R hR
      rw [comm_comp_left]
      have h2mem : ((bVectorFieldOnVanishing ρ V hV).comp B -
          B.comp (bVectorFieldOnVanishing ρ V hV)).comp R ∈ bDiffOpSubmodule ρ (k₁ + k₂) := by
        simpa [Nat.add_comm] using comp_mem_bDiffOpSubmodule ρ
          (bVectorField_comm_mem_bDiffOpSubmodule V hV hB) hR
      have hsym : diffPrincipalSymbol c (k₁ + 1) ((bVectorFieldOnVanishing ρ V hV).comp R) =
          bVectorFieldSymbol c hρ V hV * diffPrincipalSymbol c k₁ R := by
        simpa [Nat.add_comm, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ] using
          diffPrincipalSymbol_comp c hρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hR
      have hs2 : diffPrincipalSymbol c (k₁ + k₂)
          (((bVectorFieldOnVanishing ρ V hV).comp B -
            B.comp (bVectorFieldOnVanishing ρ V hV)).comp R) =
          diffPrincipalSymbol c k₂
            ((bVectorFieldOnVanishing ρ V hV).comp B - B.comp (bVectorFieldOnVanishing ρ V hV)) *
            diffPrincipalSymbol c k₁ R := by
        simpa [Nat.add_comm] using diffPrincipalSymbol_comp c hρ
          (bVectorField_comm_mem_bDiffOpSubmodule V hV hB) hR
      by_cases h0 : k₁ + k₂ = 0
      · have hk1 : k₁ = 0 := by omega
        have hk2 : k₂ = 0 := by omega
        subst hk1; subst hk2
        rcases bDiffOpSubmodule_zero_iff.mp hR with ⟨f, rfl⟩
        rcases bDiffOpSubmodule_zero_iff.mp hB with ⟨g, rfl⟩
        rw [zero_add (0 : ℕ)] at hs2
        rw [mulOnVanishing_comm_mulOnVanishing, LinearMap.comp_zero, zero_add (0 : ℕ), zero_add]
        rw [hs2, hsym, show ((0 + 1 : ℕ) : ℝ) = 1 + (0 : ℝ) by norm_num,
          bPoissonBracket_mul_left, diffPrincipalSymbol_mulOnVanishing c hρ,
          diffPrincipalSymbol_mulOnVanishing c hρ, Nat.cast_zero,
          bPoissonBracket_pullback_pullback, mul_zero, zero_add, ← smul_mul_assoc,
          show Complex.I • diffPrincipalSymbol c 0
            ((bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ g) -
              (mulOnVanishing ρ g).comp (bVectorFieldOnVanishing ρ V hV)) =
            bPoissonBracket c hρ 1 0 (bVectorFieldSymbol c hρ V hV)
              (g.comp UnitTangentBundle.baseProj) from by
            simpa [diffPrincipalSymbol_mulOnVanishing c hρ] using
              diffPrincipalSymbol_comm_bVectorField_left c hρ V hV
                (mulOnVanishing_mem_bDiffOpSubmodule ρ g)]
        exact mul_comm _ _
      · have hpos : 1 ≤ k₁ + k₂ := Nat.pos_of_ne_zero h0
        have hRcomm := comm_mem_bDiffOpSubmodule hR hB
        have h1mem : (bVectorFieldOnVanishing ρ V hV).comp (R.comp B - B.comp R) ∈
            bDiffOpSubmodule ρ (k₁ + k₂) := by
          have hstep := comp_mem_bDiffOpSubmodule ρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hRcomm
          have heq : 1 + (k₁ + k₂ - 1) = k₁ + k₂ := by omega
          rwa [heq] at hstep
        rw [diffPrincipalSymbol_add c hρ h1mem h2mem, smul_add]
        have hs1 : diffPrincipalSymbol c (k₁ + k₂)
            ((bVectorFieldOnVanishing ρ V hV).comp (R.comp B - B.comp R)) =
            bVectorFieldSymbol c hρ V hV *
              diffPrincipalSymbol c (k₁ + k₂ - 1) (R.comp B - B.comp R) := by
          have hstep := diffPrincipalSymbol_comp c hρ
            (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hRcomm
          have heq : 1 + (k₁ + k₂ - 1) = k₁ + k₂ := by omega
          rw [heq, diffPrincipalSymbol_bVectorFieldOnVanishing c hρ] at hstep
          exact hstep
        rw [hs1, hs2, hsym, show ((k₁ + 1 : ℕ) : ℝ) = 1 + (k₁ : ℝ) by push_cast; ring,
          bPoissonBracket_mul_left, ← mul_smul_comm, ih hR hB hpos, ← smul_mul_assoc,
          diffPrincipalSymbol_comm_bVectorField_left c hρ V hV hB,
          mul_comm (bPoissonBracket c hρ 1 _ _ _)]
    · simp [diffPrincipalSymbol_zero c hρ]
    · intro P₁ P₂ hP₁ hP₂ h₁ h₂
      have hsub : (P₁ + P₂).comp B - B.comp (P₁ + P₂) =
          (P₁.comp B - B.comp P₁) + (P₂.comp B - B.comp P₂) := by
        ext u; simp; abel
      have hm1 : P₁.comp B - B.comp P₁ ∈ bDiffOpSubmodule ρ (k₁ + k₂) := by
        simpa [hsub_eq] using comm_mem_bDiffOpSubmodule hP₁ hB
      have hm2 : P₂.comp B - B.comp P₂ ∈ bDiffOpSubmodule ρ (k₁ + k₂) := by
        simpa [hsub_eq] using comm_mem_bDiffOpSubmodule hP₂ hB
      rw [hsub, diffPrincipalSymbol_add c hρ hm1 hm2, smul_add, h₁, h₂,
        diffPrincipalSymbol_add c hρ hP₁ hP₂, bPoissonBracket_add_left]
    · intro a P hP h₁
      have hsub : (a • P).comp B - B.comp (a • P) = a • (P.comp B - B.comp P) := by
        ext u; simp [smul_sub]
      have hm : P.comp B - B.comp P ∈ bDiffOpSubmodule ρ (k₁ + k₂) := by
        simpa [hsub_eq] using comm_mem_bDiffOpSubmodule hP hB
      rw [hsub, diffPrincipalSymbol_smul c hρ a hm, smul_comm, h₁,
        diffPrincipalSymbol_smul c hρ a hP, bPoissonBracket_smul_left]

/-! ### Section 4: Real-Order Principal Symbol Map -/

/-- Real-order $\mathrm{b}$-principal symbol map $\sigma_{\mathrm{b}, m}(A)$ on
$\Psi_{\mathrm{b}}^m(X)$, equal to `diffPrincipalSymbol c k A` when $m = k \in \mathbb{N}$ and
$0$ otherwise. -/
def principalSymbol (c : RhoCollar ρ) (m : ℝ)
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let _ : Decidable (∃ k : ℕ, (k : ℝ) = m) := Classical.propDecidable _
  if h : ∃ k : ℕ, (k : ℝ) = m then diffPrincipalSymbol c h.choose A else 0

omit [T2Space X] in
@[simp]
lemma principalSymbol_natCast (c : RhoCollar ρ) (k : ℕ)
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    principalSymbol c (k : ℝ) A = diffPrincipalSymbol c k A := by
  have hex : ∃ j : ℕ, (j : ℝ) = (k : ℝ) := ⟨k, rfl⟩
  simp only [principalSymbol, hex, ↓reduceDIte]
  have hjk : hex.choose = k := Nat.cast_injective hex.choose_spec
  rw [hjk]

omit [T2Space X] in
lemma principalSymbol_of_not_nat (c : RhoCollar ρ) {m : ℝ} (hm : ¬∃ k : ℕ, (k : ℝ) = m)
    (A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    principalSymbol c m A = 0 := by
  simp only [principalSymbol, hm, ↓reduceDIte]

lemma principalSymbol_id (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (q : UnitTangentBundle n X) :
    principalSymbol c 0 LinearMap.id q = 1 := by
  have h := principalSymbol_natCast c 0 LinearMap.id
  rw [Nat.cast_zero, diffPrincipalSymbol_id c hρ] at h
  rw [h]; rfl

lemma principalSymbol_mulOnVanishing (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (q : UnitTangentBundle n X) :
    principalSymbol c 0 (mulOnVanishing ρ f) q = f (UnitTangentBundle.baseProj q) := by
  have h := principalSymbol_natCast c 0 (mulOnVanishing ρ f)
  rw [Nat.cast_zero, diffPrincipalSymbol_mulOnVanishing c hρ] at h
  rw [h]; rfl

lemma principalSymbol_add (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m) (hB : B ∈ psiBOp ρ m) (q : UnitTangentBundle n X) :
    principalSymbol c m (A + B) q = principalSymbol c m A q + principalSymbol c m B q := by
  by_cases hm : ∃ k : ℕ, (k : ℝ) = m
  · rcases hm with ⟨k, rfl⟩
    rw [psiBOp_natCast] at hA hB
    rw [principalSymbol_natCast, principalSymbol_natCast, principalSymbol_natCast,
      diffPrincipalSymbol_add c hρ hA hB]
    rfl
  · simp [principalSymbol_of_not_nat c hm]

lemma principalSymbol_smul (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ}
    (a : ℂ) {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m) (q : UnitTangentBundle n X) :
    principalSymbol c m (a • A) q = a * principalSymbol c m A q := by
  by_cases hm : ∃ k : ℕ, (k : ℝ) = m
  · rcases hm with ⟨k, rfl⟩
    rw [psiBOp_natCast] at hA
    rw [principalSymbol_natCast, principalSymbol_natCast, diffPrincipalSymbol_smul c hρ a hA]
    simp
  · simp [principalSymbol_of_not_nat c hm]

lemma principalSymbol_comp (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {m₁ m₂ : ℝ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m₁) (hB : B ∈ psiBOp ρ m₂) (q : UnitTangentBundle n X) :
    principalSymbol c (m₁ + m₂) (A.comp B) q =
      principalSymbol c m₁ A q * principalSymbol c m₂ B q := by
  by_cases h1 : ∃ k₁ : ℕ, (k₁ : ℝ) = m₁
  · rcases h1 with ⟨k₁, rfl⟩
    by_cases h2 : ∃ k₂ : ℕ, (k₂ : ℝ) = m₂
    · rcases h2 with ⟨k₂, rfl⟩
      rw [psiBOp_natCast] at hA hB
      rw [← Nat.cast_add, principalSymbol_natCast, principalSymbol_natCast,
        principalSymbol_natCast, diffPrincipalSymbol_comp c hρ hA hB]
      rfl
    · rw [principalSymbol_of_not_nat c h2, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]
      by_cases h12 : ∃ k : ℕ, (k : ℝ) = (k₁ : ℝ) + m₂
      · rcases h12 with ⟨k, hk⟩
        by_cases hm2 : m₂ < 0
        · rw [psiBOp_of_neg hm2, Submodule.mem_bot] at hB
          rw [hB, LinearMap.comp_zero, ← hk, principalSymbol_natCast,
            diffPrincipalSymbol_zero c hρ]
          rfl
        · have hm20 : 0 ≤ m₂ := not_lt.mp hm2
          have hlt2 : (⌊m₂⌋₊ : ℝ) < m₂ := lt_of_le_of_ne (Nat.floor_le hm20) fun heq ↦
            h2 ⟨⌊m₂⌋₊, heq⟩
          have hlt : k₁ + ⌊m₂⌋₊ < k := by
            have hreal : ((k₁ + ⌊m₂⌋₊ : ℕ) : ℝ) < (k : ℝ) := by
              push_cast; linarith
            exact_mod_cast hreal
          rw [psiBOp_natCast] at hA
          rw [psiBOp_of_nonneg hm20] at hB
          rw [← hk, principalSymbol_natCast,
            diffPrincipalSymbol_of_lt c hρ hlt (comp_mem_bDiffOpSubmodule ρ hA hB)]
          rfl
      · rw [principalSymbol_of_not_nat c h12]; rfl
  · rw [principalSymbol_of_not_nat c h1, ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul]
    by_cases h12 : ∃ k : ℕ, (k : ℝ) = m₁ + m₂
    · rcases h12 with ⟨k, hk⟩
      by_cases hm1 : m₁ < 0
      · rw [psiBOp_of_neg hm1, Submodule.mem_bot] at hA
        rw [hA, LinearMap.zero_comp, ← hk, principalSymbol_natCast, diffPrincipalSymbol_zero c hρ]
        rfl
      · by_cases hm2 : m₂ < 0
        · rw [psiBOp_of_neg hm2, Submodule.mem_bot] at hB
          rw [hB, LinearMap.comp_zero, ← hk, principalSymbol_natCast,
            diffPrincipalSymbol_zero c hρ]
          rfl
        · have hm10 : 0 ≤ m₁ := not_lt.mp hm1
          have hm20 : 0 ≤ m₂ := not_lt.mp hm2
          have hlt1 : (⌊m₁⌋₊ : ℝ) < m₁ := lt_of_le_of_ne (Nat.floor_le hm10) fun heq ↦
            h1 ⟨⌊m₁⌋₊, heq⟩
          have hlt : ⌊m₁⌋₊ + ⌊m₂⌋₊ < k := by
            have hreal : ((⌊m₁⌋₊ + ⌊m₂⌋₊ : ℕ) : ℝ) < (k : ℝ) := by
              push_cast; linarith [Nat.floor_le hm20]
            exact_mod_cast hreal
          rw [psiBOp_of_nonneg hm10] at hA
          rw [psiBOp_of_nonneg hm20] at hB
          rw [← hk, principalSymbol_natCast,
            diffPrincipalSymbol_of_lt c hρ hlt (comp_mem_bDiffOpSubmodule ρ hA hB)]
          rfl
    · rw [principalSymbol_of_not_nat c h12]; rfl

lemma principalSymbol_formalAdjoint [SecondCountableTopology X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {m : ℝ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m) (q : UnitTangentBundle n X) :
    principalSymbol c m (bFormalAdjoint hρ A) q = starRingEnd ℂ (principalSymbol c m A q) := by
  by_cases hm : ∃ k : ℕ, (k : ℝ) = m
  · rcases hm with ⟨k, rfl⟩
    rw [psiBOp_natCast] at hA
    rw [principalSymbol_natCast, principalSymbol_natCast,
      diffPrincipalSymbol_bFormalAdjoint c hρ hA]
    simp
  · simp [principalSymbol_of_not_nat c hm]

theorem principalSymbol_comm (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ) {m₁ m₂ : ℝ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m₁) (hB : B ∈ psiBOp ρ m₂) (q : UnitTangentBundle n X) :
    Complex.I * principalSymbol c (m₁ + m₂ - 1) (A.comp B - B.comp A) q =
      bPoissonBracket c hρ m₁ m₂ (principalSymbol c m₁ A) (principalSymbol c m₂ B) q := by
  by_cases h1 : ∃ k₁ : ℕ, (k₁ : ℝ) = m₁
  · rcases h1 with ⟨k₁, rfl⟩
    by_cases h2 : ∃ k₂ : ℕ, (k₂ : ℝ) = m₂
    · rcases h2 with ⟨k₂, rfl⟩
      rw [psiBOp_natCast] at hA hB
      by_cases h0 : k₁ + k₂ = 0
      · have hk1 : k₁ = 0 := by omega
        have hk2 : k₂ = 0 := by omega
        subst hk1; subst hk2
        rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
        rcases bDiffOpSubmodule_zero_iff.mp hB with ⟨g, rfl⟩
        have hnot : ¬∃ k : ℕ, (k : ℝ) = (0 : ℕ) + (0 : ℕ) - 1 := by
          rintro ⟨k, hk⟩; push_cast at hk; linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [principalSymbol_of_not_nat c hnot, principalSymbol_natCast, principalSymbol_natCast,
          Nat.cast_zero, diffPrincipalSymbol_mulOnVanishing c hρ,
          diffPrincipalSymbol_mulOnVanishing c hρ, bPoissonBracket_pullback_pullback]
        simp
      · have hpos : 1 ≤ k₁ + k₂ := Nat.pos_of_ne_zero h0
        have hcast : ((k₁ + k₂ - 1 : ℕ) : ℝ) = (k₁ : ℝ) + (k₂ : ℝ) - 1 := by
          rw [Nat.cast_sub hpos]; push_cast; ring
        rw [← hcast, principalSymbol_natCast, principalSymbol_natCast, principalSymbol_natCast]
        simpa only [ContMDiffMap.complex_smul_apply] using
          congrArg (fun h : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ h q)
            (diffPrincipalSymbol_comm c hρ hA hB hpos)
    · rw [principalSymbol_of_not_nat c h2, bPoissonBracket_zero_right]
      change Complex.I * principalSymbol c ((k₁ : ℝ) + m₂ - 1) (A.comp B - B.comp A) q = 0
      by_cases h12 : ∃ k : ℕ, (k : ℝ) = (k₁ : ℝ) + m₂ - 1
      · rcases h12 with ⟨k, hk⟩
        by_cases hm2 : m₂ < 0
        · rw [psiBOp_of_neg hm2, Submodule.mem_bot] at hB
          rw [hB, LinearMap.comp_zero, LinearMap.zero_comp, sub_self, ← hk,
            principalSymbol_natCast, diffPrincipalSymbol_zero c hρ]
          simp
        · have hm20 : 0 ≤ m₂ := not_lt.mp hm2
          have hlt2 : (⌊m₂⌋₊ : ℝ) < m₂ := lt_of_le_of_ne (Nat.floor_le hm20) fun heq ↦
            h2 ⟨⌊m₂⌋₊, heq⟩
          rw [psiBOp_natCast] at hA
          rw [psiBOp_of_nonneg hm20] at hB
          by_cases h0 : k₁ + ⌊m₂⌋₊ = 0
          · have hk1 : k₁ = 0 := by omega
            have hk2 : ⌊m₂⌋₊ = 0 := by omega
            rw [hk1] at hA; rw [hk2] at hB
            rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
            rcases bDiffOpSubmodule_zero_iff.mp hB with ⟨g, rfl⟩
            rw [mulOnVanishing_comm_mulOnVanishing, ← hk, principalSymbol_natCast,
              diffPrincipalSymbol_zero c hρ]
            simp
          · have hlt : k₁ + ⌊m₂⌋₊ - 1 < k := by
              have hle : k₁ + ⌊m₂⌋₊ ≤ k := by
                have hreal : ((k₁ + ⌊m₂⌋₊ : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
                  push_cast; linarith
                exact Nat.lt_succ_iff.mp (by exact_mod_cast hreal)
              omega
            rw [← hk, principalSymbol_natCast,
              diffPrincipalSymbol_of_lt c hρ hlt (comm_mem_bDiffOpSubmodule hA hB)]
            simp
      · rw [principalSymbol_of_not_nat c h12]; simp
  · rw [principalSymbol_of_not_nat c h1, bPoissonBracket_zero_left]
    change Complex.I * principalSymbol c (m₁ + m₂ - 1) (A.comp B - B.comp A) q = 0
    by_cases h12 : ∃ k : ℕ, (k : ℝ) = m₁ + m₂ - 1
    · rcases h12 with ⟨k, hk⟩
      by_cases hm1 : m₁ < 0
      · rw [psiBOp_of_neg hm1, Submodule.mem_bot] at hA
        rw [hA, LinearMap.zero_comp, LinearMap.comp_zero, sub_self, ← hk,
          principalSymbol_natCast, diffPrincipalSymbol_zero c hρ]
        simp
      · by_cases hm2 : m₂ < 0
        · rw [psiBOp_of_neg hm2, Submodule.mem_bot] at hB
          rw [hB, LinearMap.comp_zero, LinearMap.zero_comp, sub_self, ← hk,
            principalSymbol_natCast, diffPrincipalSymbol_zero c hρ]
          simp
        · have hm10 : 0 ≤ m₁ := not_lt.mp hm1
          have hm20 : 0 ≤ m₂ := not_lt.mp hm2
          have hlt1 : (⌊m₁⌋₊ : ℝ) < m₁ := lt_of_le_of_ne (Nat.floor_le hm10) fun heq ↦
            h1 ⟨⌊m₁⌋₊, heq⟩
          rw [psiBOp_of_nonneg hm10] at hA
          rw [psiBOp_of_nonneg hm20] at hB
          by_cases h0 : ⌊m₁⌋₊ + ⌊m₂⌋₊ = 0
          · have hk1 : ⌊m₁⌋₊ = 0 := by omega
            have hk2 : ⌊m₂⌋₊ = 0 := by omega
            rw [hk1] at hA; rw [hk2] at hB
            rcases bDiffOpSubmodule_zero_iff.mp hA with ⟨f, rfl⟩
            rcases bDiffOpSubmodule_zero_iff.mp hB with ⟨g, rfl⟩
            rw [mulOnVanishing_comm_mulOnVanishing, ← hk, principalSymbol_natCast,
              diffPrincipalSymbol_zero c hρ]
            simp
          · have hlt : ⌊m₁⌋₊ + ⌊m₂⌋₊ - 1 < k := by
              have hle : ⌊m₁⌋₊ + ⌊m₂⌋₊ ≤ k := by
                have hreal : ((⌊m₁⌋₊ + ⌊m₂⌋₊ : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
                  push_cast; linarith [Nat.floor_le hm20]
                exact Nat.lt_succ_iff.mp (by exact_mod_cast hreal)
              omega
            rw [← hk, principalSymbol_natCast,
              diffPrincipalSymbol_of_lt c hρ hlt (comm_mem_bDiffOpSubmodule hA hB)]
            simp
    · rw [principalSymbol_of_not_nat c h12]; simp

end DiffPrincipalSymbol

end Microlocal
