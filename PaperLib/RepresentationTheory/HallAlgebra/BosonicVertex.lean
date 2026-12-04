module

public import PaperLib.RepresentationTheory.HallAlgebra.FockHeisenberg
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Multi-Color Bosonic Fock Space and Bernstein–Jing Schur Vertex Operators

Concrete multi-color bosonic Fock-space calculus on `MvPolynomial (ℕ+ × X) K` over a
characteristic-zero field `K`: Weyl–Heisenberg operators, symmetric Fock inner product with exact
adjointness, field-valued divided-power exponentials, normal-ordered vertex modes, and
Bernstein–Jing Schur vertex operators.

## Main declarations

- `BosonicVertex.bosonCreate`, `BosonicVertex.bosonDiff`, `BosonicVertex.bosonAnnihilate`,
  `BosonicVertex.lie_bosonDiff_bosonCreate`, `BosonicVertex.lie_bosonAnnihilate_bosonCreate`,
  `BosonicVertex.monomialWeight`, `BosonicVertex.bosonicFockInner`,
  `BosonicVertex.bosonicFockInner_bosonCreate_left`, `BosonicVertex.colorWeight`,
  `BosonicVertex.colorDeg`, `BosonicVertex.LowersColorWeight`.
- `BosonicVertex.lie_fockExp_of_scalar_field`, `BosonicVertex.fockExp_exchange_field`,
  `BosonicVertex.fockExp_one_sub_pow_neg`, `BosonicVertex.fockExp_neg_one`,
  `BosonicVertex.fockExp_alt_one`, `BosonicVertex.normalVertexMode`,
  `BosonicVertex.normalVertexMode_apply_eq_sum_of_le`,
  `BosonicVertex.normalVertexMode_mul_apply_of_exchange`.
- `BosonicVertex.schurMode`, `BosonicVertex.schurStarMode`, `BosonicVertex.schurModeProd`,
  `BosonicVertex.schurMode_anticomm`, `BosonicVertex.schurMode_ofFn_prod_vac`,
  `BosonicVertex.schurMode_one_sq_vac_ne_zero`.
-/

@[expose] public section

namespace BosonicVertex

open FockSpaceHeisenberg

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Multi-color bosonic Fock space, Weyl–Heisenberg operators, and Fock inner product -/

section BosonicFockSpace

variable {K : Type*} [Field K] {X : Type*}

/-- Creation operator multiplying by $p_n(x) = X_{(n, x)}$ on `MvPolynomial (ℕ+ × X) K`. -/
noncomputable def bosonCreate (n : ℕ+) (x : X) : Module.End K (MvPolynomial (ℕ+ × X) K) :=
  LinearMap.mulLeft K (MvPolynomial.X (n, x))

@[simp, grind =] theorem bosonCreate_apply (n : ℕ+) (x : X) (f : MvPolynomial (ℕ+ × X) K) :
    bosonCreate n x f = MvPolynomial.X (n, x) * f := rfl

/-- Partial-derivative annihilation operator $\partial / \partial p_n(x)$ on Fock space. -/
noncomputable def bosonDiff (n : ℕ+) (x : X) : Module.End K (MvPolynomial (ℕ+ × X) K) :=
  (MvPolynomial.pderiv (n, x)).toLinearMap

@[simp, grind =] theorem bosonDiff_apply (n : ℕ+) (x : X) (f : MvPolynomial (ℕ+ × X) K) :
    bosonDiff n x f = MvPolynomial.pderiv (n, x) f := rfl

/-- Weighted annihilation operator $\gamma(n, x)\,\partial / \partial p_n(x)$ on Fock space. -/
noncomputable def bosonAnnihilate (γ : ℕ+ → X → K) (n : ℕ+) (x : X) :
    Module.End K (MvPolynomial (ℕ+ × X) K) := γ n x • bosonDiff n x

@[simp, grind =] theorem bosonAnnihilate_apply (γ : ℕ+ → X → K) (n : ℕ+) (x : X)
    (f : MvPolynomial (ℕ+ × X) K) :
    bosonAnnihilate γ n x f = γ n x • MvPolynomial.pderiv (n, x) f := rfl

/-- Creation operators commute pairwise across all modes and colors. -/
theorem commute_bosonCreate (m n : ℕ+) (x y : X) :
    Commute (bosonCreate (K := K) m x) (bosonCreate n y) :=
  LinearMap.ext fun _ ↦ by simp [mul_left_comm]

/-- Partial-derivative annihilation operators commute pairwise across all modes and colors. -/
theorem commute_bosonDiff (m n : ℕ+) (x y : X) :
    Commute (bosonDiff (K := K) m x) (bosonDiff n y) :=
  LinearMap.ext fun f ↦ MvPolynomial.pderiv_comm (m, x) (n, y) f

/-- Weighted annihilation operators commute pairwise across all modes and colors. -/
theorem commute_bosonAnnihilate (γ : ℕ+ → X → K) (m n : ℕ+) (x y : X) :
    Commute (bosonAnnihilate γ m x) (bosonAnnihilate γ n y) :=
  ((commute_bosonDiff (K := K) m n x y).smul_left _).smul_right _

/-- Canonical Weyl–Heisenberg commutator $[\partial_{(m, x)}, X_{(n, y)}] =
\delta_{m, n}\delta_{x, y} \cdot 1$. -/
theorem lie_bosonDiff_bosonCreate [DecidableEq X] (m n : ℕ+) (x y : X) :
    ⁅bosonDiff (K := K) m x, bosonCreate (K := K) n y⁆ = if m = n ∧ x = y then 1 else 0 := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, bosonDiff_apply,
    bosonCreate_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
  by_cases h : m = n ∧ x = y
  · have hp : (n, y) = (m, x) := Prod.ext h.1.symm h.2.symm; simp [h, hp]
  · have hp : (n, y) ≠ (m, x) := fun e ↦ h ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
    simp [h, hp]

/-- Weighted Weyl–Heisenberg commutator $[\gamma(m, x)\partial_{(m, x)}, X_{(n, y)}] =
\delta_{m, n}\delta_{x, y}\,\gamma(m, x)\cdot 1$. -/
theorem lie_bosonAnnihilate_bosonCreate [DecidableEq X] (γ : ℕ+ → X → K) (m n : ℕ+) (x y : X) :
    ⁅bosonAnnihilate γ m x, bosonCreate (K := K) n y⁆ =
      if m = n ∧ x = y then γ m x • 1 else 0 := by
  rw [bosonAnnihilate, smul_lie, lie_bosonDiff_bosonCreate]; split_ifs <;> simp

/-- Diagonal monomial norm weight $\prod_{p \in \mathrm{supp}(\alpha)} \alpha(p)!\,
\gamma(p_1, p_2)^{\alpha(p)}$. -/
def monomialWeight (γ : ℕ+ → X → K) (α : (ℕ+ × X) →₀ ℕ) : K :=
  ∏ p ∈ α.support, ((α p).factorial : K) * (γ p.1 p.2) ^ (α p)

theorem monomialWeight_def (γ : ℕ+ → X → K) (α : (ℕ+ × X) →₀ ℕ) :
    monomialWeight γ α = ∏ p ∈ α.support, ((α p).factorial : K) * (γ p.1 p.2) ^ (α p) := rfl

@[simp, grind =] theorem monomialWeight_zero (γ : ℕ+ → X → K) :
    monomialWeight γ (0 : (ℕ+ × X) →₀ ℕ) = 1 := by simp [monomialWeight]

/-- Adding a single boson at $p = (n, x)$ multiplies `monomialWeight` by
$(\alpha(p) + 1) \gamma(n, x)$. -/
theorem monomialWeight_add_single (γ : ℕ+ → X → K) (α : (ℕ+ × X) →₀ ℕ) (p : ℕ+ × X) :
    monomialWeight γ (α + Finsupp.single p 1) =
      ((α p + 1 : ℕ) : K) * γ p.1 p.2 * monomialWeight γ α := by
  classical
  let f (β : (ℕ+ × X) →₀ ℕ) (q : ℕ+ × X) : K := ((β q).factorial : K) * (γ q.1 q.2) ^ (β q)
  have hf0 : ∀ β q, q ∉ β.support → f β q = 1 := fun β q hq ↦ by
    simp [f, Finsupp.notMem_support_iff.mp hq]
  have hsub : (α + Finsupp.single p 1).support ⊆ insert p α.support := fun q hq ↦ by
    rcases eq_or_ne q p with rfl | hqp; · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr (by
      simpa [Finsupp.single_eq_of_ne hqp] using Finsupp.mem_support_iff.mp hq))
  have herase : ∏ q ∈ (insert p α.support).erase p, f (α + Finsupp.single p 1) q =
      ∏ q ∈ (insert p α.support).erase p, f α q :=
    Finset.prod_congr rfl fun q hq ↦ by simp [f, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hq).1]
  rw [monomialWeight, monomialWeight, Finset.prod_subset hsub (fun q _ ↦ hf0 _ q),
    Finset.prod_subset (Finset.subset_insert p _) (fun q _ ↦ hf0 _ q),
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self p _),
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self p _), herase]
  simp only [f, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    pow_succ]; ring

/-- Symmetric bosonic Fock bilinear form $\langle -, - \rangle_\gamma$ on `MvPolynomial (ℕ+ × X) K`
making monomials $X^\alpha$ orthogonal with squared norm `monomialWeight γ α`. -/
noncomputable def bosonicFockInner (γ : ℕ+ → X → K) :
    LinearMap.BilinForm K (MvPolynomial (ℕ+ × X) K) :=
  LinearMap.mk₂ K (fun f g ↦ f.coeff.sum fun α c ↦ c * g.coeff α * monomialWeight γ α)
    (fun _ _ _ ↦ by
      rw [AddMonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring))
    (fun _ _ _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
      simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Finsupp.sum, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Finsupp.sum, AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem bosonicFockInner_apply (γ : ℕ+ → X → K) (f g : MvPolynomial (ℕ+ × X) K) :
    bosonicFockInner γ f g = f.coeff.sum fun α c ↦ c * g.coeff α * monomialWeight γ α := rfl

/-- Evaluation of `BosonicVertex.bosonicFockInner` on basis monomials. -/
theorem bosonicFockInner_monomial [DecidableEq X] (γ : ℕ+ → X → K)
    (α β : (ℕ+ × X) →₀ ℕ) (a b : K) :
    bosonicFockInner γ (MvPolynomial.monomial α a) (MvPolynomial.monomial β b) =
      if α = β then a * b * monomialWeight γ α else 0 := by
  rw [bosonicFockInner_apply]; change (Finsupp.single α a).sum _ = _
  rw [Finsupp.sum_single_index (by simp), MvPolynomial.coeff_monomial]
  by_cases h : α = β <;> simp [h, Ne.symm]

@[simp, grind =] theorem bosonicFockInner_one_one (γ : ℕ+ → X → K) :
    bosonicFockInner γ 1 1 = 1 := by classical simpa using bosonicFockInner_monomial γ 0 0 1 1

/-- Symmetry of the bosonic Fock bilinear form. -/
theorem bosonicFockInner_symm (γ : ℕ+ → X → K) (f g : MvPolynomial (ℕ+ × X) K) :
    bosonicFockInner γ f g = bosonicFockInner γ g f := by
  classical
  simp only [bosonicFockInner_apply, Finsupp.sum]
  have h1 : (∑ α ∈ f.coeff.support, f.coeff α * g.coeff α * monomialWeight γ α) =
      ∑ α ∈ f.coeff.support ∪ g.coeff.support, f.coeff α * g.coeff α * monomialWeight γ α :=
    Finset.sum_subset Finset.subset_union_left fun α _ hα ↦ by
      simp [Finsupp.notMem_support_iff.mp hα]
  have h2 : (∑ α ∈ g.coeff.support, g.coeff α * f.coeff α * monomialWeight γ α) =
      ∑ α ∈ f.coeff.support ∪ g.coeff.support, g.coeff α * f.coeff α * monomialWeight γ α :=
    Finset.sum_subset Finset.subset_union_right fun α _ hα ↦ by
      simp [Finsupp.notMem_support_iff.mp hα]
  rw [h1, h2]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact adjointness between `bosonCreate n x` and `bosonAnnihilate γ n x` under
`bosonicFockInner γ`. -/
theorem bosonicFockInner_bosonCreate_left (γ : ℕ+ → X → K) (n : ℕ+) (x : X)
    (u v : MvPolynomial (ℕ+ × X) K) :
    bosonicFockInner γ (bosonCreate n x u) v =
      bosonicFockInner γ u (bosonAnnihilate γ n x v) := by
  classical
  induction u using MvPolynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | monomial α a =>
    induction v using MvPolynomial.induction_on' with
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial β b =>
      simp only [bosonCreate_apply, bosonAnnihilate_apply, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.pderiv_monomial, LinearMap.map_smul,
        smul_eq_mul, add_comm (Finsupp.single (n, x) 1) α]
      rw [bosonicFockInner_monomial, bosonicFockInner_monomial]
      by_cases hβ : β (n, x) = 0
      · simp [hβ, show α + Finsupp.single (n, x) 1 ≠ β from fun heq ↦ by
          have := congrArg (fun d : (ℕ+ × X) →₀ ℕ ↦ d (n, x)) heq; simp [hβ] at this]
      · have hiff : α + Finsupp.single (n, x) 1 = β ↔ α = β - Finsupp.single (n, x) 1 :=
          ⟨by rintro rfl; ext p; simp, fun h ↦ by
            subst h; ext p; rcases eq_or_ne p (n, x) with rfl | hp
            · simpa using Nat.sub_add_cancel (Nat.pos_of_ne_zero hβ)
            · simp [Finsupp.single_eq_of_ne hp]⟩
        by_cases h : α = β - Finsupp.single (n, x) 1
        · have h' : α + Finsupp.single (n, x) 1 = β := hiff.mpr h
          have hval : β (n, x) = α (n, x) + 1 := by rw [← h']; simp
          have hL : (if α + Finsupp.single (n, x) 1 = β then
              1 * a * b * monomialWeight γ (α + Finsupp.single (n, x) 1) else 0) =
              a * b * (((α (n, x) + 1 : ℕ) : K) * γ n x * monomialWeight γ α) := by
            rw [monomialWeight_add_single]; simp [h']
          rw [hL, show (if α = β - Finsupp.single (n, x) 1 then
              a * (b * (β (n, x) : K)) * monomialWeight γ α else 0) =
              a * (b * ((α (n, x) + 1 : ℕ) : K)) * monomialWeight γ α by rw [hval]; simp [h]]; ring
        · simp only [mt hiff.mp h, ↓reduceIte, h, mul_zero]

/-- Color-$x$ weighted degree $\mathrm{wt}_x(\alpha) = \sum_{n \ge 1} n \cdot \alpha(n, x)$. -/
def colorWeight [DecidableEq X] (x : X) (α : (ℕ+ × X) →₀ ℕ) : ℕ :=
  α.sum fun p k ↦ if p.2 = x then p.1.1 * k else 0

theorem colorWeight_def [DecidableEq X] (x : X) (α : (ℕ+ × X) →₀ ℕ) :
    colorWeight x α = α.sum fun p k ↦ if p.2 = x then p.1.1 * k else 0 := rfl

@[simp, grind =] theorem colorWeight_zero [DecidableEq X] (x : X) :
    colorWeight x (0 : (ℕ+ × X) →₀ ℕ) = 0 := rfl

@[simp, grind =] theorem colorWeight_add [DecidableEq X] (x : X) (α β : (ℕ+ × X) →₀ ℕ) :
    colorWeight x (α + β) = colorWeight x α + colorWeight x β :=
  Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp)
    (fun _ _ _ ↦ by split_ifs <;> simp [Nat.mul_add])

@[simp, grind =] theorem colorWeight_single [DecidableEq X] (x : X) (p : ℕ+ × X) (k : ℕ) :
    colorWeight x (Finsupp.single p k) = if p.2 = x then p.1.1 * k else 0 :=
  Finsupp.sum_single_index (by split_ifs <;> simp)

/-- Color-$x$ weighted degree $\mathrm{deg}_x(f) = \sup_{\alpha \in \mathrm{supp}(f)}
\mathrm{wt}_x(\alpha)$ of a polynomial $f$. -/
noncomputable def colorDeg [DecidableEq X] (x : X) (f : MvPolynomial (ℕ+ × X) K) : ℕ :=
  f.support.sup (colorWeight x)

theorem colorDeg_def [DecidableEq X] (x : X) (f : MvPolynomial (ℕ+ × X) K) :
    colorDeg x f = f.support.sup (colorWeight x) := rfl

@[simp, grind =] theorem colorDeg_zero [DecidableEq X] (x : X) :
    colorDeg x (0 : MvPolynomial (ℕ+ × X) K) = 0 := by simp [colorDeg]

@[simp, grind =] theorem colorDeg_one [DecidableEq X] (x : X) :
    colorDeg x (1 : MvPolynomial (ℕ+ × X) K) = 0 :=
  Nat.eq_zero_of_le_zero ((Finset.sup_mono MvPolynomial.support_monomial_subset).trans (by simp))

theorem colorWeight_le_colorDeg [DecidableEq X] {x : X} {f : MvPolynomial (ℕ+ × X) K}
    {α : (ℕ+ × X) →₀ ℕ} (hα : α ∈ f.support) : colorWeight x α ≤ colorDeg x f :=
  Finset.le_sup (f := colorWeight x) hα

theorem colorDeg_monomial_le [DecidableEq X] (x : X) (α : (ℕ+ × X) →₀ ℕ) (a : K) :
    colorDeg x (MvPolynomial.monomial α a) ≤ colorWeight x α :=
  (Finset.sup_mono MvPolynomial.support_monomial_subset).trans (by simp)

/-- Endomorphism $T$ lowers color-$x$ weight by at least $m$: every $\beta \in \mathrm{supp}(T f)$
satisfies $\mathrm{wt}_x(\beta) + m \le \mathrm{deg}_x(f)$. -/
def LowersColorWeight [DecidableEq X] (x : X) (m : ℕ)
    (T : Module.End K (MvPolynomial (ℕ+ × X) K)) : Prop :=
  ∀ (f : MvPolynomial (ℕ+ × X) K) (β : (ℕ+ × X) →₀ ℕ),
    β ∈ (T f).support → colorWeight x β + m ≤ colorDeg x f

@[simp, grind =] theorem lowersColorWeight_iff [DecidableEq X] (x : X) (m : ℕ)
    (T : Module.End K (MvPolynomial (ℕ+ × X) K)) :
    LowersColorWeight x m T ↔ ∀ (f : MvPolynomial (ℕ+ × X) K) (β : (ℕ+ × X) →₀ ℕ),
      β ∈ (T f).support → colorWeight x β + m ≤ colorDeg x f := Iff.rfl

theorem LowersColorWeight.apply_eq_zero [DecidableEq X] {x : X} {m : ℕ}
    {T : Module.End K (MvPolynomial (ℕ+ × X) K)} (hT : LowersColorWeight x m T)
    {f : MvPolynomial (ℕ+ × X) K} (hf : colorDeg x f < m) : T f = 0 := by
  by_contra hne
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.mpr fun h0 ↦ hne (AddMonoidAlgebra.ext h0)
  have := hT f β hβ; omega

theorem LowersColorWeight.colorDeg_le [DecidableEq X] {x : X} {m : ℕ}
    {T : Module.End K (MvPolynomial (ℕ+ × X) K)} (hT : LowersColorWeight x m T)
    (f : MvPolynomial (ℕ+ × X) K) : colorDeg x (T f) ≤ colorDeg x f :=
  Finset.sup_le fun β hβ ↦ Nat.le_of_add_right_le (hT f β hβ)

theorem lowersColorWeight_one [DecidableEq X] (x : X) :
    LowersColorWeight (K := K) x 0 1 := fun _ _ hβ ↦ by simpa using colorWeight_le_colorDeg hβ

theorem lowersColorWeight_zero [DecidableEq X] (x : X) (m : ℕ) :
    LowersColorWeight (K := K) x m 0 := fun _ _ hβ ↦ by simp at hβ

theorem LowersColorWeight.add [DecidableEq X] {x : X} {m : ℕ}
    {S T : Module.End K (MvPolynomial (ℕ+ × X) K)}
    (hS : LowersColorWeight x m S) (hT : LowersColorWeight x m T) :
    LowersColorWeight x m (S + T) := fun f β hβ ↦
  (Finset.mem_union.mp (MvPolynomial.support_add hβ)).elim (hS f β) (hT f β)

theorem LowersColorWeight.smul [DecidableEq X] {x : X} {m : ℕ} (c : K)
    {T : Module.End K (MvPolynomial (ℕ+ × X) K)} (hT : LowersColorWeight x m T) :
    LowersColorWeight x m (c • T) := fun f β hβ ↦ hT f β (MvPolynomial.support_smul hβ)

theorem LowersColorWeight.sum [DecidableEq X] {ι : Type*} (s : Finset ι) {x : X} {m : ℕ}
    (F : ι → Module.End K (MvPolynomial (ℕ+ × X) K))
    (hF : ∀ i ∈ s, LowersColorWeight x m (F i)) : LowersColorWeight x m (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact lowersColorWeight_zero x m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem LowersColorWeight.mul [DecidableEq X] {x : X} {m₁ m₂ : ℕ}
    {S T : Module.End K (MvPolynomial (ℕ+ × X) K)}
    (hS : LowersColorWeight x m₁ S) (hT : LowersColorWeight x m₂ T) :
    LowersColorWeight x (m₁ + m₂) (S * T) := fun f β hβ ↦ by
  have hne : (T f).support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
    have : T f = 0 := AddMonoidAlgebra.ext h0; simp [this] at hβ
  obtain ⟨γ, hγ, hsup⟩ := Finset.exists_mem_eq_sup (T f).support hne (colorWeight x)
  have h1 : colorWeight x β + m₁ ≤ colorWeight x γ := hsup ▸ hS (T f) β hβ
  have h2 := hT f γ hγ; omega

/-- Partial differentiation `bosonDiff n x` lowers color-$x$ weight by $n$. -/
theorem lowersColorWeight_bosonDiff [DecidableEq X] (n : ℕ+) (x : X) :
    LowersColorWeight (K := K) x n.1 (bosonDiff n x) := fun f β hβ ↦ by
  have hmem : β + Finsupp.single (n, x) 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]; intro h0; apply MvPolynomial.mem_support_iff.mp hβ
    rw [MvPolynomial.as_sum f, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    change (MvPolynomial.pderiv (n, x) (MvPolynomial.monomial α (f.coeff α))).coeff β = 0
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]; split_ifs with h
    · by_cases hαz : α (n, x) = 0; · simp [hαz]
      have hαeq : β + Finsupp.single (n, x) 1 = α := by
        rw [← h]; ext p; rcases eq_or_ne p (n, x) with rfl | hp
        · simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hαz)]
        · simp [Finsupp.single_eq_of_ne hp]
      rw [← hαeq, h0, zero_mul]
    · rfl
  simpa [colorWeight_add, colorWeight_single] using colorWeight_le_colorDeg (x := x) hmem

/-- Scaled creation sequences of the same color commute pairwise for all positive modes. -/
theorem commute_createSeq (x : X) (c₁ c₂ : ℕ → K) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Commute (if h : 0 < i then c₁ i • bosonCreate (K := K) ⟨i, h⟩ x else 0)
      (if h : 0 < j then c₂ j • bosonCreate (K := K) ⟨j, h⟩ x else 0) := by
  have hi0 : 0 < i := hi; have hj0 : 0 < j := hj
  simp only [hi0, hj0, ↓reduceDIte]
  exact ((commute_bosonCreate (K := K) ⟨i, hi0⟩ ⟨j, hj0⟩ x x).smul_left _).smul_right _

/-- Scaled partial-derivative sequences of the same color commute pairwise for positive modes. -/
theorem commute_diffSeq (x : X) (d₁ d₂ : ℕ → K) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Commute (if h : 0 < i then d₁ i • bosonDiff (K := K) ⟨i, h⟩ x else 0)
      (if h : 0 < j then d₂ j • bosonDiff (K := K) ⟨j, h⟩ x else 0) := by
  have hi0 : 0 < i := hi; have hj0 : 0 < j := hj
  simp only [hi0, hj0, ↓reduceDIte]
  exact ((commute_bosonDiff (K := K) ⟨i, hi0⟩ ⟨j, hj0⟩ x x).smul_left _).smul_right _

/-- Commutator between scaled partial-derivative and creation sequences of color $x$. -/
theorem lie_diffSeq_createSeq (x : X) (d c : ℕ → K) {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) :
    ⁅if h : 0 < m then d m • bosonDiff (K := K) ⟨m, h⟩ x else 0,
      if h : 0 < j then c j • bosonCreate (K := K) ⟨j, h⟩ x else 0⁆ =
      if j = m then (d m * c m) • (1 : Module.End K (MvPolynomial (ℕ+ × X) K)) else 0 := by
  classical
  have hm0 : 0 < m := hm; have hj0 : 0 < j := hj
  let pm : ℕ+ := ⟨m, hm0⟩; let pj : ℕ+ := ⟨j, hj0⟩
  simp only [hm0, hj0, ↓reduceDIte, smul_lie, lie_smul]
  rw [show bosonDiff (K := K) ⟨m, hm0⟩ x = bosonDiff pm x from rfl,
    show bosonCreate (K := K) ⟨j, hj0⟩ x = bosonCreate pj x from rfl, lie_bosonDiff_bosonCreate]
  by_cases hjm : j = m
  · subst hjm; simp only [↓reduceIte, show pm = pj from rfl, and_self, smul_smul]; rw [mul_comm]
  · simp [hjm, show pm ≠ pj from fun h ↦ hjm (congrArg PNat.val h).symm]

end BosonicFockSpace

/-! ### Field-valued divided-power exponentials and normal-ordered vertex modes -/

private theorem ratCast_smul_eq_field (K : Type*) [Field K] [CharZero K] {A : Type*} [Ring A]
    [Algebra K A] [Algebra ℚ A] (q : ℚ) (a : A) : q • a = (q : K) • a := by
  rw [← Rat.smul_one_eq_cast, smul_assoc, one_smul]

section FieldExponentials

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A] [Algebra ℚ A]

private theorem sum_Icc_if_le_sub {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → M) (N k : ℕ) :
    (∑ x ∈ Finset.Icc 1 N, if k ≤ N - x then G x (N - k - x) else 0) =
      if k ≤ N then ∑ x ∈ Finset.Icc 1 (N - k), G x (N - k - x) else 0 := by
  by_cases hk : k ≤ N
  · simp only [hk, ↓reduceIte]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : N - k ≤ N))]
    · exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.mem_Icc] at hx; simp [show k ≤ N - x by omega]
    · intro x hx hnot; rw [Finset.mem_Icc] at hx hnot; simp [show ¬ k ≤ N - x by omega]
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_Icc] at hx; simp [show ¬ k ≤ N - x by omega]

/-- Field-valued scalar derivation of `fockExp`: if $[y, X_j] = \delta_{j, m}\, m s \cdot 1$ for
$s \in K$, then $[y, E_d(X)] = \mathbf{1}_{m \le d}\, s E_{d - m}(X)$. -/
theorem lie_fockExp_of_scalar_field (X : ℕ → A) {y : A} {m : ℕ} (hm : 1 ≤ m) (s : K)
    (hyX : ∀ j, 1 ≤ j → ⁅y, X j⁆ = if j = m then ((m : K) * s) • (1 : A) else 0) (d : ℕ) :
    ⁅y, fockExp X d⁆ = if m ≤ d then s • fockExp X (d - m) else 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | d; · simp [show ¬ m ≤ 0 by omega, Ring.lie_def]
    rw [fockExp_succ, lie_smul, lie_sum]
    have hterm : ∀ j ∈ Finset.Icc 1 (d + 1), ⁅y, X j * fockExp X (d + 1 - j)⁆ =
        (if j = m then ((m : K) * s) • fockExp X (d + 1 - m) else 0) +
        (if m ≤ d + 1 - j then s • (X j * fockExp X (d + 1 - m - j)) else 0) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [show ⁅y, X j * fockExp X (d + 1 - j)⁆ =
          ⁅y, X j⁆ * fockExp X (d + 1 - j) + X j * ⁅y, fockExp X (d + 1 - j)⁆ by
        simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel,
        hyX j hj.1, ih (d + 1 - j) (by omega)]
      congr 1; · split_ifs with hjm <;> simp [hjm]
      · split_ifs; · rw [mul_smul_comm, Nat.sub_right_comm]
        · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      sum_Icc_if_le_sub (fun x v ↦ s • (X x * fockExp X v)) (d + 1) m]
    by_cases hmd : m ≤ d + 1
    · simp only [hmd, Finset.mem_Icc.mpr ⟨hm, hmd⟩, ↓reduceIte, ← Finset.smul_sum]
      rw [sum_Icc_mul_fockExp X (d + 1 - m), ratCast_smul_eq_field K, ratCast_smul_eq_field K,
        smul_smul, ← add_smul, smul_smul]; congr 1
      simp only [Rat.cast_inv, Rat.cast_natCast]
      have hsum : (m : K) + ((d + 1 - m : ℕ) : K) = ((d + 1 : ℕ) : K) := by
        exact_mod_cast Nat.add_sub_of_le hmd
      have hd0 : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      rw [show (m : K) * s + s * ((d + 1 - m : ℕ) : K) = ((d + 1 : ℕ) : K) * s by
        rw [← hsum]; ring, inv_mul_cancel_left₀ hd0]
    · simp [hmd, show m ∉ Finset.Icc 1 (d + 1) from fun h ↦ hmd (Finset.mem_Icc.mp h).2]

private theorem fockExp_exchange_field_sum_aux {M : Type*} [AddCommMonoid M] [Module K M]
    (γ : ℕ → K) (H : ℕ → M) (e d : ℕ) :
    (∑ m ∈ Finset.Icc 1 (e + 1), if m ≤ d then
        ∑ x ∈ Finset.range (d - m + 1),
          if x ≤ e + 1 - m then (γ m * fockExp γ x) • H (m + x) else 0 else 0) =
      ∑ r ∈ Finset.range (d + 1), if r ≤ e + 1 then ((r : K) * fockExp γ r) • H r else 0 := by
  have hexp : ∀ m ∈ Finset.Icc 1 (e + 1), (if m ≤ d then ∑ x ∈ Finset.range (d - m + 1),
        if x ≤ e + 1 - m then (γ m * fockExp γ x) • H (m + x) else 0 else 0) =
      ∑ r ∈ Finset.range (d + 1),
        if m ≤ r ∧ r ≤ e + 1 then (γ m * fockExp γ (r - m)) • H r else 0 := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm; by_cases hmd : m ≤ d
    · simp only [hmd, ↓reduceIte]; symm
      rw [show d + 1 = m + (d - m + 1) by omega, Finset.sum_range_add,
        Finset.sum_eq_zero (fun x hx ↦ by
          rw [Finset.mem_range] at hx; simp [show ¬ (m ≤ x ∧ x ≤ e + 1) by omega]), zero_add]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [show (m + x ≤ e + 1) ↔ (x ≤ e + 1 - m) by omega]
    · simp only [hmd, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun r hr ↦ by
        rw [Finset.mem_range] at hr; simp [show ¬ (m ≤ r ∧ r ≤ e + 1) by omega]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases r with _ | r; · simp
  by_cases hre : r + 1 ≤ e + 1
  · simp only [hre, and_true, ↓reduceIte]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hre)]
    · have hrec := sum_Icc_mul_fockExp γ (r + 1)
      rw [Rat.smul_def, Rat.cast_natCast] at hrec; rw [← hrec, Finset.sum_smul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [Finset.mem_Icc] at hx; simp [hx.2]
    · intro x hx hnot; rw [Finset.mem_Icc] at hx hnot; simp [show ¬ x ≤ r + 1 by omega]
  · simp [hre]

/-- Field-valued bosonic exchange identity: if $Y$ commutes pairwise and
$[Y_m, X_j] = \delta_{j, m}\, m \gamma_m \cdot 1$ for $\gamma : \mathbb{N} \to K$, then
$E_e(Y) E_d(X) = \sum_{r = 0}^d \mathbf{1}_{r \le e}\, E_r(\gamma)\, E_{d - r}(X) E_{e - r}(Y)$. -/
theorem fockExp_exchange_field {X Y : ℕ → A} {γ : ℕ → K}
    (hYY : ∀ i j, 1 ≤ i → 1 ≤ j → Commute (Y i) (Y j))
    (hYX : ∀ m j, 1 ≤ m → 1 ≤ j → ⁅Y m, X j⁆ = if j = m then ((m : K) * γ m) • (1 : A) else 0)
    (e d : ℕ) :
    fockExp Y e * fockExp X d = ∑ r ∈ Finset.range (d + 1),
      if r ≤ e then fockExp γ r • (fockExp X (d - r) * fockExp Y (e - r)) else 0 := by
  induction e using Nat.strong_induction_on generalizing d with
  | ind e ih =>
    rcases e with _ | e; · rw [Finset.sum_range_succ']; simp
    have he1 : ((e + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    suffices hmul : ((e + 1 : ℕ) : ℚ) • (fockExp Y (e + 1) * fockExp X d) =
        ((e + 1 : ℕ) : ℚ) • ∑ r ∈ Finset.range (d + 1),
          if r ≤ e + 1 then fockExp γ r • (fockExp X (d - r) * fockExp Y (e + 1 - r)) else 0 by
      rw [← inv_smul_smul₀ he1 (fockExp Y (e + 1) * fockExp X d), hmul, inv_smul_smul₀ he1]
    have hstep : ∀ m ∈ Finset.Icc 1 (e + 1), Y m * fockExp Y (e + 1 - m) * fockExp X d =
        (if m ≤ d then ∑ x ∈ Finset.range (d - m + 1), if x ≤ e + 1 - m then
            (γ m * fockExp γ x) • (fockExp X (d - (m + x)) * fockExp Y (e + 1 - (m + x)))
          else 0 else 0) +
        ∑ r ∈ Finset.range (d + 1), if r ≤ e + 1 - m then
            fockExp γ r • (fockExp X (d - r) * (Y m * fockExp Y (e + 1 - r - m))) else 0 :=
      fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        rw [(commute_fockExp_of_commute (fun j hj ↦ hYY m j hm.1 hj) (e + 1 - m)).eq, mul_assoc,
          show Y m * fockExp X d = ⁅Y m, fockExp X d⁆ + fockExp X d * Y m by
            rw [Ring.lie_def, sub_add_cancel],
          mul_add, lie_fockExp_of_scalar_field X hm.1 (γ m) (hYX m · hm.1) d]
        congr 1
        · split_ifs
          · rw [mul_smul_comm, ih (e + 1 - m) (by omega) (d - m), Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs; · rw [smul_smul, Nat.sub_sub, Nat.sub_sub]
            · simp
          · simp
        · rw [← mul_assoc, ih (e + 1 - m) (by omega) d, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs
          · rw [smul_mul_assoc, mul_assoc,
              (commute_fockExp_of_commute (fun j hj ↦ hYY m j hm.1 hj) (e + 1 - m - r)).symm.eq,
              Nat.sub_right_comm]
          · simp
    rw [← smul_mul_assoc, fockExp_mul_natCast, Finset.sum_mul, Finset.sum_congr rfl hstep,
      Finset.sum_add_distrib,
      fockExp_exchange_field_sum_aux γ (fun r ↦ fockExp X (d - r) * fockExp Y (e + 1 - r)) e d,
      Finset.sum_comm (s := Finset.Icc 1 (e + 1)), ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sum_Icc_if_le_sub (fun m v ↦ fockExp γ r • (fockExp X (d - r) * (Y m * fockExp Y v)))
      (e + 1) r]
    by_cases hre : r ≤ e + 1
    · simp only [hre, ↓reduceIte, ← Finset.smul_sum, ← Finset.mul_sum]
      rw [sum_Icc_mul_fockExp Y (e + 1 - r), mul_smul_comm, ratCast_smul_eq_field K, smul_smul,
        ← add_smul, ratCast_smul_eq_field K, smul_smul]; congr 1
      simp only [Rat.cast_natCast]
      have hsum : (r : K) + ((e + 1 - r : ℕ) : K) = ((e + 1 : ℕ) : K) := by
        exact_mod_cast Nat.add_sub_of_le hre
      rw [← hsum]; ring
    · simp [hre]

/-- Closed form $\exp(-\sum_{m \ge 1} (1 - t^m) z^m / m) = (1 - z)/(1 - t z)$ in $K$. -/
theorem fockExp_one_sub_pow_neg (t : K) (r : ℕ) :
    fockExp (fun m ↦ -(1 - t ^ m)) r = if r = 0 then 1 else (t - 1) * t ^ (r - 1) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | r; · simp
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hr1 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have hmul := fockExp_mul_natCast (fun m ↦ -(1 - t ^ m)) r
    rw [Rat.smul_def, Rat.cast_natCast, Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)] at hmul
    simp only [Nat.sub_self, fockExp_zero, mul_one] at hmul
    have hIcc : Finset.Icc 1 r = (Finset.range r).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
    have hsum : (∑ m ∈ Finset.Icc 1 r, -(1 - t ^ m) *
          fockExp (fun k ↦ -(1 - t ^ k)) (r + 1 - m)) =
        (r : K) * ((t - 1) * t ^ r) - (t ^ r - 1) := by
      rw [hIcc, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
      have hcongr : ∀ j ∈ Finset.range r,
          -(1 - t ^ (j + 1)) * fockExp (fun k ↦ -(1 - t ^ k)) (r + 1 - (j + 1)) =
            (t - 1) * t ^ r - (t - 1) * t ^ (r - 1 - j) := fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [ih (r + 1 - (j + 1)) (by omega)]
        simp only [show r + 1 - (j + 1) = r - j by omega, show r - j ≠ 0 by omega, ↓reduceIte]
        have hpow : t ^ (j + 1) * t ^ (r - 1 - j) = t ^ r := by rw [← pow_add]; congr 1; omega
        rw [show r - j - 1 = r - 1 - j by omega]; linear_combination (t - 1) * hpow
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_range_reflect (fun j ↦ t ^ j) r,
        mul_comm (t - 1) (∑ j ∈ Finset.range r, _), geom_sum_mul]
    rw [hsum] at hmul; apply mul_left_cancel₀ hr1; rw [hmul]; push_cast; ring

/-- Closed form $\exp(-\sum_{m \ge 1} z^m / m) = 1 - z$ in $K$. -/
theorem fockExp_neg_one (r : ℕ) :
    fockExp (fun _ ↦ (-1 : K)) r = if r = 0 then 1 else if r = 1 then -1 else 0 := by
  have heq : ∀ n, fockExp (fun _ ↦ (-1 : K)) n =
      fockExp (fun m ↦ -(1 - (0 : K) ^ m)) n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | n; · simp
      rw [fockExp_succ, fockExp_succ]; congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [zero_pow (by omega : m ≠ 0), sub_zero, ih (n + 1 - m) (by omega)]
  rw [heq r, fockExp_one_sub_pow_neg]; rcases r with _ | _ | r <;> simp

/-- Closed form $\exp(\sum_{m \ge 1} (-1)^{m - 1} z^m / m) = 1 + z$ in $K$. -/
theorem fockExp_alt_one (r : ℕ) :
    fockExp (fun m ↦ (-1 : K) ^ (m - 1)) r = if r = 0 then 1 else if r = 1 then 1 else 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | r; · simp
    · simp [fockExp_succ]
    · simp only [Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte, fockExp_succ]
      suffices h0 : (∑ m ∈ Finset.Icc 1 (r + 2),
          (-1 : K) ^ (m - 1) * fockExp (fun k ↦ (-1 : K) ^ (k - 1)) (r + 2 - m)) = 0 by
        rw [h0, smul_zero]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 2),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1),
        Finset.sum_eq_zero fun m hm ↦ by
          rw [Finset.mem_Icc] at hm; rw [ih (r + 2 - m) (by omega)]
          simp [show r + 2 - m ≠ 0 by omega, show r + 2 - m ≠ 1 by omega]]
      simp [show r + 2 - (r + 1) = 1 by omega, ih 1 (by omega), pow_succ]

end FieldExponentials

/-! ### Local nilpotency, Fock adjointness, and normal-ordered vertex modes -/

section NormalOrderedVertex

variable {K : Type*} [Field K] [CharZero K] {X : Type*}

/-- If each $D_m$ ($m \ge 1$) lowers color-$x$ weight by $m$, then `fockExp D e` lowers color-$x$
weight by $e$. -/
theorem lowersColorWeight_fockExp [DecidableEq X] {x : X}
    {D : ℕ → Module.End K (MvPolynomial (ℕ+ × X) K)}
    (hD : ∀ m, 1 ≤ m → LowersColorWeight x m (D m)) (e : ℕ) :
    LowersColorWeight x e (fockExp D e) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rcases e with _ | e; · rw [fockExp_zero]; exact lowersColorWeight_one x
    rw [fockExp_succ, ratCast_smul_eq_field K]
    refine LowersColorWeight.smul _ (LowersColorWeight.sum _ _ fun m hm ↦ ?_)
    rw [Finset.mem_Icc] at hm
    have hmul := (hD m hm.1).mul (ih (e + 1 - m) (by omega)); rwa [Nat.add_sub_of_le hm.2] at hmul

/-- Divided-power exponential of a scaled partial-derivative sequence lowers color-$x$ weight
by $e$. -/
theorem lowersColorWeight_fockExp_diffSeq [DecidableEq X] (x : X) (d : ℕ → K) (e : ℕ) :
    LowersColorWeight x e
      (fockExp (fun m ↦ if h : 0 < m then d m • bosonDiff (K := K) ⟨m, h⟩ x else 0) e) :=
  lowersColorWeight_fockExp (fun m hm ↦ by
    have hm0 : 0 < m := hm; simp only [hm0, ↓reduceDIte]
    exact (lowersColorWeight_bosonDiff (K := K) ⟨m, hm0⟩ x).smul _) e

/-- Local nilpotency: if each $D_m$ lowers color-$x$ weight by $m$, then `fockExp D e f = 0` for
$e > \mathrm{deg}_x(f)$. -/
theorem fockExp_apply_eq_zero_of_lt [DecidableEq X] {x : X}
    {D : ℕ → Module.End K (MvPolynomial (ℕ+ × X) K)}
    (hD : ∀ m, 1 ≤ m → LowersColorWeight x m (D m)) {e : ℕ}
    {f : MvPolynomial (ℕ+ × X) K} (hf : colorDeg x f < e) : fockExp D e f = 0 :=
  (lowersColorWeight_fockExp hD e).apply_eq_zero hf

/-- Adjointness of `fockExp` under `bosonicFockInner γ`. -/
theorem bosonicFockInner_fockExp_left (γ : ℕ+ → X → K)
    {M N : ℕ → Module.End K (MvPolynomial (ℕ+ × X) K)}
    (hMN : ∀ m, 1 ≤ m → ∀ u v, bosonicFockInner γ (M m u) v = bosonicFockInner γ u (N m v))
    (hNN : ∀ i j, 1 ≤ i → 1 ≤ j → Commute (N i) (N j))
    (r : ℕ) (u v : MvPolynomial (ℕ+ × X) K) :
    bosonicFockInner γ (fockExp M r u) v = bosonicFockInner γ u (fockExp N r v) := by
  induction r using Nat.strong_induction_on generalizing u v with
  | ind r ih =>
    rcases r with _ | r; · simp
    rw [fockExp_succ, fockExp_succ, ratCast_smul_eq_field K, ratCast_smul_eq_field K]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm; rw [hMN m hm.1, ih (r + 1 - m) (by omega)]
    have happ := LinearMap.congr_fun
      (commute_fockExp_of_commute (fun j hj ↦ hNN m j hm.1 hj) (r + 1 - m)).eq v
    simpa [mul_apply_eq_comp] using congrArg (bosonicFockInner γ u) happ.symm

/-- If every $M_m$ ($m \ge 1$) is left multiplication by $p_m$, then
$E_d(M)(g) = E_d(M)(1) \cdot g$. -/
theorem fockExp_mulLeft_apply {p : ℕ → MvPolynomial (ℕ+ × X) K}
    {M : ℕ → Module.End K (MvPolynomial (ℕ+ × X) K)}
    (hM : ∀ m, 1 ≤ m → M m = LinearMap.mulLeft K (p m))
    (d : ℕ) (g : MvPolynomial (ℕ+ × X) K) : fockExp M d g = fockExp M d 1 * g := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | d; · simp
    rw [fockExp_succ, ratCast_smul_eq_field K]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp, smul_mul_assoc,
      Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [hM m hm.1, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ih (d + 1 - m) (by omega),
      mul_assoc]

/-- Normal-ordered vertex-operator mode $V_k(E^+, E^-)$ on `MvPolynomial (ℕ+ × X) K` relative to
color $x$. -/
noncomputable def normalVertexMode [DecidableEq X]
    (Ep En : ℕ → Module.End K (MvPolynomial (ℕ+ × X) K)) (x : X) (k : ℤ) :
    Module.End K (MvPolynomial (ℕ+ × X) K) where
  toFun f := f.coeff.sum fun α c ↦ c • ∑ e ∈ Finset.range (colorWeight x α + 1),
    if 0 ≤ k + (e : ℤ) then Ep (k + (e : ℤ)).toNat (En e (MvPolynomial.monomial α 1)) else 0
  map_add' _ _ := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _)
  map_smul' _ _ := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    simp only [Finsupp.sum, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

omit [CharZero K] in
theorem normalVertexMode_def [DecidableEq X]
    (Ep En : ℕ → Module.End K (MvPolynomial (ℕ+ × X) K)) (x : X) (k : ℤ)
    (f : MvPolynomial (ℕ+ × X) K) :
    normalVertexMode Ep En x k f =
      f.coeff.sum fun α c ↦ c • ∑ e ∈ Finset.range (colorWeight x α + 1),
        if 0 ≤ k + (e : ℤ) then
          Ep (k + (e : ℤ)).toNat (En e (MvPolynomial.monomial α 1)) else 0 := rfl

omit [CharZero K] in
/-- Stabilization of `normalVertexMode` at any cutoff $N \ge \mathrm{deg}_x(f)$. -/
theorem normalVertexMode_apply_eq_sum_of_le [DecidableEq X]
    {Ep En : ℕ → Module.End K (MvPolynomial (ℕ+ × X) K)} {x : X}
    (hEn : ∀ e, LowersColorWeight x e (En e)) (k : ℤ) (f : MvPolynomial (ℕ+ × X) K)
    {N : ℕ} (hN : colorDeg x f ≤ N) :
    normalVertexMode Ep En x k f =
      ∑ e ∈ Finset.range (N + 1),
        if 0 ≤ k + (e : ℤ) then Ep (k + (e : ℤ)).toNat (En e f) else 0 := by
  change f.coeff.sum (fun α c ↦ c • ∑ e ∈ Finset.range (colorWeight x α + 1),
    if 0 ≤ k + (e : ℤ) then Ep (k + (e : ℤ)).toNat (En e (MvPolynomial.monomial α 1)) else 0) = _
  rw [Finsupp.sum]
  have hcongr : ∀ α ∈ f.coeff.support,
      f.coeff α • (∑ e ∈ Finset.range (colorWeight x α + 1),
        if 0 ≤ k + (e : ℤ) then Ep (k + (e : ℤ)).toNat (En e (MvPolynomial.monomial α 1)) else 0) =
      ∑ e ∈ Finset.range (N + 1), f.coeff α • (if 0 ≤ k + (e : ℤ) then
        Ep (k + (e : ℤ)).toNat (En e (MvPolynomial.monomial α 1)) else 0) := fun α hα ↦ by
    rw [Finset.smul_sum]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
      ((colorWeight_le_colorDeg hα).trans hN))) fun e he hnot ↦ ?_
    rw [Finset.mem_range] at he hnot; split_ifs
    · simp [(hEn e).apply_eq_zero (lt_of_le_of_lt (colorDeg_monomial_le x α 1) (by omega))]
    · simp
  rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · conv_rhs => rw [MvPolynomial.as_sum f]
    simp only [map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← map_smul, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  · simp

omit [CharZero K] in
/-- Vacuum evaluation of `normalVertexMode`: on $1$, only $e = 0$ contributes. -/
theorem normalVertexMode_vac [DecidableEq X]
    (Ep En : ℕ → Module.End K (MvPolynomial (ℕ+ × X) K)) (x : X) (k : ℤ) (hEn0 : En 0 = 1) :
    normalVertexMode Ep En x k 1 = if 0 ≤ k then Ep k.toNat 1 else 0 := by
  change (1 : MvPolynomial (ℕ+ × X) K).coeff.sum (fun α c ↦ c • ∑ e ∈ Finset.range
    (colorWeight x α + 1),
    if 0 ≤ k + (e : ℤ) then Ep (k + (e : ℤ)).toNat (En e (MvPolynomial.monomial α 1)) else 0) = _
  have h1 : (1 : MvPolynomial (ℕ+ × X) K).coeff = Finsupp.single 0 1 := rfl
  rw [h1, Finsupp.sum_single_index (by simp)]; simp [hEn0, MvPolynomial.monomial_zero']

omit [CharZero K] in
/-- Normal-ordering expansion of a product of two `normalVertexMode` operators given an exchange
relation between `En₁` and `Ep₂`. -/
theorem normalVertexMode_mul_apply_of_exchange [DecidableEq X]
    {Ep₁ En₁ Ep₂ En₂ : ℕ → Module.End K (MvPolynomial (ℕ+ × X) K)} {x : X} {c : ℕ → K}
    (hEn₁ : ∀ e, LowersColorWeight x e (En₁ e)) (hEn₂ : ∀ e, LowersColorWeight x e (En₂ e))
    (hExch : ∀ e d, En₁ e * Ep₂ d = ∑ r ∈ Finset.range (d + 1),
      if r ≤ e then c r • (Ep₂ (d - r) * En₁ (e - r)) else 0)
    (a b : ℤ) (f : MvPolynomial (ℕ+ × X) K) :
    (normalVertexMode Ep₁ En₁ x a * normalVertexMode Ep₂ En₂ x b) f =
      ∑ u ∈ Finset.range (colorDeg x f + 1), ∑ v ∈ Finset.range (colorDeg x f + 1),
        if 0 ≤ b + (v : ℤ) then ∑ r ∈ Finset.range ((b + (v : ℤ)).toNat + 1),
          if 0 ≤ a + (u : ℤ) + (r : ℤ) then
            c r • (Ep₁ (a + (u : ℤ) + (r : ℤ)).toNat * Ep₂ ((b + (v : ℤ)).toNat - r) *
              (En₁ u * En₂ v)) f else 0 else 0 := by
  set D := colorDeg x f
  let T₂ (v : ℕ) := if 0 ≤ b + (v : ℤ) then Ep₂ (b + (v : ℤ)).toNat (En₂ v f) else 0
  let N₁ := max (2 * D + b.natAbs) ((Finset.range (D + 1)).sup fun v ↦ colorDeg x (T₂ v))
  have hN₁L : 2 * D + b.natAbs ≤ N₁ := le_max_left _ _
  have hN₁R : ((Finset.range (D + 1)).sup fun v ↦ colorDeg x (T₂ v)) ≤ N₁ := le_max_right _ _
  rw [mul_apply_eq_comp, normalVertexMode_apply_eq_sum_of_le hEn₂ b f le_rfl, map_sum,
    Finset.sum_comm]; refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.mem_range] at hv; by_cases hbv : 0 ≤ b + (v : ℤ)
  · simp only [hbv, ↓reduceIte]
    have hdeg : colorDeg x (Ep₂ (b + (v : ℤ)).toNat (En₂ v f)) ≤ N₁ := by
      have hmem := Finset.le_sup (f := fun w ↦ colorDeg x (T₂ w)) (Finset.mem_range.mpr hv)
      simpa [T₂, hbv] using hmem.trans hN₁R
    rw [normalVertexMode_apply_eq_sum_of_le hEn₁ a _ hdeg]
    set d₂ := (b + (v : ℤ)).toNat; have hd₂_le : d₂ ≤ D + b.natAbs := by omega
    have hstep : ∀ e₁ ∈ Finset.range (N₁ + 1),
        (if 0 ≤ a + (e₁ : ℤ) then Ep₁ (a + (e₁ : ℤ)).toNat (En₁ e₁ (Ep₂ d₂ (En₂ v f))) else 0) =
        ∑ r ∈ Finset.range (d₂ + 1), if r ≤ e₁ then if 0 ≤ a + (e₁ : ℤ) then
          c r • (Ep₁ (a + (e₁ : ℤ)).toNat * Ep₂ (d₂ - r) * (En₁ (e₁ - r) * En₂ v)) f
        else 0 else 0 := fun e₁ _ ↦ by
      by_cases hae : 0 ≤ a + (e₁ : ℤ)
      · simp only [hae, ↓reduceIte]
        have happ := LinearMap.congr_fun (hExch e₁ d₂) (En₂ v f)
        simp only [mul_apply_eq_comp, LinearMap.sum_apply] at happ
        rw [happ, map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
      · simp [hae]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.sum_comm (s := Finset.range (D + 1))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    rw [show N₁ + 1 = r + (N₁ + 1 - r) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (fun e₁ he₁ ↦ by
        rw [Finset.mem_range] at he₁; simp [show ¬ r ≤ e₁ by omega]), zero_add]
    have hcu : ∀ u ∈ Finset.range (N₁ + 1 - r),
        (if r ≤ r + u then if 0 ≤ a + ((r + u : ℕ) : ℤ) then
          c r • (Ep₁ (a + ((r + u : ℕ) : ℤ)).toNat * Ep₂ (d₂ - r) *
            (En₁ (r + u - r) * En₂ v)) f else 0 else 0) =
        if 0 ≤ a + (u : ℤ) + (r : ℤ) then
          c r • (Ep₁ (a + (u : ℤ) + (r : ℤ)).toNat * Ep₂ (d₂ - r) * (En₁ u * En₂ v)) f
        else 0 := fun u _ ↦ by
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, Nat.cast_add,
        show a + ((r : ℤ) + (u : ℤ)) = a + (u : ℤ) + (r : ℤ) by ring]
    rw [Finset.sum_congr rfl hcu]; symm
    refine Finset.sum_subset (Finset.range_mono (by omega : D + 1 ≤ N₁ + 1 - r)) fun u hu h ↦ ?_
    rw [Finset.mem_range] at hu h
    have hzero : (En₁ u * En₂ v) f = 0 := ((hEn₁ u).mul (hEn₂ v)).apply_eq_zero (by omega)
    split_ifs <;> simp [hzero]
  · simp [hbv]

omit [Field K] [CharZero K] in
/-- Pascal decomposition of a sum over $(r + 1)$-element subsets of `Fin (l + 1)` by membership of
`0`. -/
theorem sum_powersetCard_fin_succ {M : Type*} [AddCommMonoid M] (l r : ℕ)
    (F : Finset (Fin (l + 1)) → M) :
    (∑ s ∈ Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin (l + 1))), F s) =
      (∑ s ∈ Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin l)),
        F ((Finset.mapEmbedding (Fin.succEmb l)).toEmbedding s)) +
      (∑ s ∈ Finset.powersetCard r (Finset.univ : Finset (Fin l)),
        F (insert 0 ((Finset.mapEmbedding (Fin.succEmb l)).toEmbedding s))) := by
  let emb := (Finset.mapEmbedding (Fin.succEmb l)).toEmbedding
  have huniv : (Finset.univ : Finset (Fin (l + 1))) =
      insert 0 ((Finset.univ : Finset (Fin l)).map (Fin.succEmb l)) := by
    ext i; cases i using Fin.cases <;> simp
  rw [huniv, Finset.powersetCard_succ_insert (by simp), Finset.powersetCard_map,
    Finset.powersetCard_map, Finset.sum_union, Finset.sum_image, Finset.sum_map, Finset.sum_map]
  · intro _ hs₁ _ hs₂ h
    rcases Finset.mem_map.mp hs₁ with ⟨t₁, _, rfl⟩; rcases Finset.mem_map.mp hs₂ with ⟨t₂, _, rfl⟩
    simpa [emb, Finset.erase_insert] using congrArg (fun u ↦ u.erase 0) h
  · rw [Finset.disjoint_left]; intro s hs0 hs1
    rcases Finset.mem_map.mp hs0 with ⟨t, _, rfl⟩; rcases Finset.mem_image.mp hs1 with ⟨u, _, hu⟩
    have h0 : (0 : Fin (l + 1)) ∈ insert 0 u := Finset.mem_insert_self _ _
    rw [hu] at h0; simp at h0

end NormalOrderedVertex

/-! ### Concrete Bernstein–Jing Schur vertex operators -/

section SchurVertex

variable {K : Type*} [Field K] [CharZero K] {X : Type*}

/-- Raising sequence $p_m(x)$ for the Bernstein–Jing Schur vertex operator $S(z)$. -/
noncomputable def schurRaiseSeq (x : X) (m : ℕ) : Module.End K (MvPolynomial (ℕ+ × X) K) :=
  if h : 0 < m then bosonCreate ⟨m, h⟩ x else 0

omit [CharZero K] in
theorem schurRaiseSeq_def (x : X) (m : ℕ) :
    schurRaiseSeq (K := K) x m = if h : 0 < m then bosonCreate ⟨m, h⟩ x else 0 := rfl

/-- Lowering sequence $-m \partial_{p_m(x)}$ for the Bernstein–Jing Schur vertex operator $S(z)$. -/
noncomputable def schurLowerSeq (x : X) (m : ℕ) : Module.End K (MvPolynomial (ℕ+ × X) K) :=
  if h : 0 < m then (-(m : K)) • bosonDiff ⟨m, h⟩ x else 0

omit [CharZero K] in
theorem schurLowerSeq_def (x : X) (m : ℕ) :
    schurLowerSeq (K := K) x m = if h : 0 < m then (-(m : K)) • bosonDiff ⟨m, h⟩ x else 0 := rfl

/-- Bernstein–Jing Schur vertex operator mode $S_n(x)$ on `MvPolynomial (ℕ+ × X) K`. -/
noncomputable def schurMode [DecidableEq X] (x : X) (n : ℤ) :
    Module.End K (MvPolynomial (ℕ+ × X) K) :=
  normalVertexMode (fockExp (schurRaiseSeq x)) (fockExp (schurLowerSeq x)) x n

theorem schurMode_def [DecidableEq X] (x : X) (n : ℤ) :
    schurMode (K := K) x n =
      normalVertexMode (fockExp (schurRaiseSeq x)) (fockExp (schurLowerSeq x)) x n := rfl

/-- Raising sequence $-p_m(x)$ for the dual Schur vertex operator $S^*(z)$. -/
noncomputable def schurStarRaiseSeq (x : X) (m : ℕ) : Module.End K (MvPolynomial (ℕ+ × X) K) :=
  if h : 0 < m then -bosonCreate ⟨m, h⟩ x else 0

omit [CharZero K] in
theorem schurStarRaiseSeq_def (x : X) (m : ℕ) :
    schurStarRaiseSeq (K := K) x m = if h : 0 < m then -bosonCreate ⟨m, h⟩ x else 0 := rfl

/-- Lowering sequence $m \partial_{p_m(x)}$ for the dual Schur vertex operator $S^*(z)$. -/
noncomputable def schurStarLowerSeq (x : X) (m : ℕ) : Module.End K (MvPolynomial (ℕ+ × X) K) :=
  if h : 0 < m then (m : K) • bosonDiff ⟨m, h⟩ x else 0

omit [CharZero K] in
theorem schurStarLowerSeq_def (x : X) (m : ℕ) :
    schurStarLowerSeq (K := K) x m = if h : 0 < m then (m : K) • bosonDiff ⟨m, h⟩ x else 0 := rfl

/-- Dual Bernstein–Jing Schur vertex operator mode $S_n^*(x)$ (coefficient of $z^{-n}$). -/
noncomputable def schurStarMode [DecidableEq X] (x : X) (n : ℤ) :
    Module.End K (MvPolynomial (ℕ+ × X) K) :=
  normalVertexMode (fockExp (schurStarRaiseSeq x)) (fockExp (schurStarLowerSeq x)) x (-n)

theorem schurStarMode_def [DecidableEq X] (x : X) (n : ℤ) :
    schurStarMode (K := K) x n =
      normalVertexMode (fockExp (schurStarRaiseSeq x)) (fockExp (schurStarLowerSeq x)) x (-n) :=
  rfl

/-- Product $S_{\mu_0}(x) \cdots S_{\mu_{\ell - 1}}(x)$ of Schur vertex modes along a list $\mu$. -/
noncomputable def schurModeProd [DecidableEq X] (x : X) (μ : List ℤ) :
    Module.End K (MvPolynomial (ℕ+ × X) K) := (μ.map (schurMode x)).prod

theorem schurModeProd_def [DecidableEq X] (x : X) (μ : List ℤ) :
    schurModeProd (K := K) x μ = (μ.map (schurMode x)).prod := rfl

@[simp] theorem schurModeProd_nil [DecidableEq X] (x : X) :
    schurModeProd (K := K) x [] = 1 := rfl

@[simp] theorem schurModeProd_cons [DecidableEq X] (x : X) (n : ℤ) (μ : List ℤ) :
    schurModeProd (K := K) x (n :: μ) = schurMode x n * schurModeProd x μ := rfl

/-- Vacuum evaluation $S_n(x) \cdot 1 = h_n(x)$ (and $0$ for $n < 0$). -/
theorem schurMode_vac [DecidableEq X] (x : X) (n : ℤ) :
    schurMode (K := K) x n 1 =
      if 0 ≤ n then fockExp (schurRaiseSeq x) n.toNat 1 else 0 :=
  normalVertexMode_vac _ _ x n (fockExp_zero _)

omit [CharZero K] in
private theorem schurRaiseSeq_eq (x : X) (m : ℕ) :
    schurRaiseSeq (K := K) x m = if h : 0 < m then (1 : K) • bosonCreate ⟨m, h⟩ x else 0 := by
  simp [schurRaiseSeq]

private theorem lowersColorWeight_schurLower [DecidableEq X] (x : X) (e : ℕ) :
    LowersColorWeight x e (fockExp (schurLowerSeq (K := K) x) e) :=
  lowersColorWeight_fockExp_diffSeq x (fun m ↦ -(m : K)) e

private theorem schur_fockExp_exchange (x : X) (e d : ℕ) :
    fockExp (schurLowerSeq (K := K) x) e * fockExp (schurRaiseSeq (K := K) x) d =
      ∑ r ∈ Finset.range (d + 1), if r ≤ e then
        (if r = 0 then (1 : K) else if r = 1 then -1 else 0) •
          (fockExp (schurRaiseSeq (K := K) x) (d - r) *
            fockExp (schurLowerSeq (K := K) x) (e - r)) else 0 := by
  have h := fockExp_exchange_field (K := K) (A := Module.End K (MvPolynomial (ℕ+ × X) K))
    (X := schurRaiseSeq (K := K) x) (Y := schurLowerSeq (K := K) x) (γ := fun _ ↦ (-1 : K))
    (fun _ _ hi hj ↦ commute_diffSeq x (fun m ↦ -(m : K)) (fun m ↦ -(m : K)) hi hj)
    (fun m j hm hj ↦ by
      rw [schurLowerSeq, schurRaiseSeq_eq, lie_diffSeq_createSeq x (fun k ↦ -(k : K)) (fun _ ↦ 1)
        hm hj]; simp) e d
  rw [h]; exact Finset.sum_congr rfl fun r _ ↦ by rw [fockExp_neg_one]

private theorem schur_fockExp_exchange_two (x : X) (e d : ℕ) :
    fockExp (schurLowerSeq (K := K) x) e * fockExp (schurRaiseSeq (K := K) x) d =
      fockExp (schurRaiseSeq (K := K) x) d * fockExp (schurLowerSeq (K := K) x) e -
        if 1 ≤ d ∧ 1 ≤ e then
          fockExp (schurRaiseSeq (K := K) x) (d - 1) *
            fockExp (schurLowerSeq (K := K) x) (e - 1) else 0 := by
  rw [schur_fockExp_exchange]; rcases d with _ | d; · simp
  rw [Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add]
  simp only [Nat.zero_le, ↓reduceIte, one_smul, Nat.sub_zero, Nat.succ_ne_zero,
    Nat.add_sub_cancel, Nat.succ_le_succ_iff, true_and]
  by_cases he : 1 ≤ e <;> simp [he, sub_eq_add_neg, add_comm]

/-- Fermionic anticommutation of Bernstein–Jing Schur vertex operators:
$S_m(x) S_n(x) + S_{n - 1}(x) S_{m + 1}(x) = 0$. -/
theorem schurMode_anticomm [DecidableEq X] (x : X) (m n : ℤ) :
    schurMode (K := K) x m * schurMode x n + schurMode x (n - 1) * schurMode x (m + 1) = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  set D := colorDeg x f
  let A (a b : ℤ) (u v : ℕ) := if 0 ≤ a + (u : ℤ) ∧ 0 ≤ b + (v : ℤ) then
    (fockExp (schurRaiseSeq (K := K) x) (a + (u : ℤ)).toNat *
      fockExp (schurRaiseSeq (K := K) x) (b + (v : ℤ)).toNat *
      (fockExp (schurLowerSeq (K := K) x) u * fockExp (schurLowerSeq (K := K) x) v)) f else 0
  have hAsym : ∀ a b u v, A a b u v = A b a v u := fun a b u v ↦ by
    simp only [A, and_comm]; split_ifs
    · have hcR := commute_fockExp (M := schurRaiseSeq (K := K) x) (N := schurRaiseSeq (K := K) x)
        (hMN := fun i j hi hj ↦ by
          rw [schurRaiseSeq_eq, schurRaiseSeq_eq]
          exact commute_createSeq x (fun _ ↦ 1) (fun _ ↦ 1) hi hj)
        (a + (u : ℤ)).toNat (b + (v : ℤ)).toNat
      have hcL := commute_fockExp (M := schurLowerSeq (K := K) x) (N := schurLowerSeq (K := K) x)
        (hMN := fun _ _ hi hj ↦ commute_diffSeq x (fun k ↦ -(k : K)) (fun k ↦ -(k : K)) hi hj) u v
      rw [hcR.eq, hcL.eq]
    · rfl
  have hexpand : ∀ a b : ℤ, (schurMode (K := K) x a * schurMode (K := K) x b) f =
      ∑ u ∈ Finset.range (D + 1), ∑ v ∈ Finset.range (D + 1),
        (A a b u v - A (a + 1) (b - 1) u v) := fun a b ↦ by
    unfold schurMode
    rw [normalVertexMode_mul_apply_of_exchange (lowersColorWeight_schurLower x)
      (lowersColorWeight_schurLower x) (schur_fockExp_exchange x)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hbv : 0 ≤ b + (v : ℤ)
    · simp only [hbv, ↓reduceIte]
      rcases hd₂ : (b + (v : ℤ)).toNat with _ | d₂'
      · simp [A, hbv, show ¬ 0 ≤ b - 1 + (v : ℤ) by omega, hd₂]
      · rw [Finset.sum_range_succ', Finset.sum_range_succ',
          Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add]
        simp only [A, hbv, show 0 ≤ b - 1 + (v : ℤ) by omega, and_true, hd₂,
          show (b - 1 + (v : ℤ)).toNat = d₂' by omega, Nat.cast_zero, add_zero, ↓reduceIte,
          one_smul, Nat.sub_zero, Nat.zero_add, Nat.cast_one, Nat.succ_ne_zero,
          Nat.add_sub_cancel, neg_smul, show a + (u : ℤ) + 1 = a + 1 + (u : ℤ) by ring]
        split_ifs <;> abel
    · simp [A, hbv, show ¬ 0 ≤ b - 1 + (v : ℤ) by omega]
  simp only [LinearMap.add_apply, LinearMap.zero_apply]
  rw [hexpand m n, hexpand (n - 1) (m + 1),
    Finset.sum_comm (s := Finset.range (D + 1)) (t := Finset.range (D + 1))
      (f := fun u v ↦ A (n - 1) (m + 1) u v - A (n - 1 + 1) (m + 1 - 1) u v),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [hAsym (n - 1) (m + 1) v u, hAsym (n - 1 + 1) (m + 1 - 1) v u,
    show n - 1 + 1 = n by ring, show m + 1 - 1 = m by ring]; abel

private theorem schurRaise_apply_eq_mul [DecidableEq X] (x : X) (k : ℤ)
    (g : MvPolynomial (ℕ+ × X) K) :
    (if 0 ≤ k then fockExp (schurRaiseSeq (K := K) x) k.toNat g else 0) =
      schurMode x k 1 * g := by
  rw [schurMode_vac]; split_ifs with hk
  · exact fockExp_mulLeft_apply (p := fun m ↦ if h : 0 < m then MvPolynomial.X (⟨m, h⟩, x) else 0)
      (fun m hm ↦ by have hm0 : 0 < m := hm; simp [schurRaiseSeq, hm0, bosonCreate]) _ g
  · simp

private theorem schurLower_mul_hElem [DecidableEq X] (x : X) (e : ℕ) (k : ℤ)
    (g : MvPolynomial (ℕ+ × X) K) :
    fockExp (schurLowerSeq (K := K) x) e (schurMode x k 1 * g) =
      schurMode x k 1 * fockExp (schurLowerSeq x) e g -
        if 1 ≤ e then schurMode x (k - 1) 1 * fockExp (schurLowerSeq x) (e - 1) g else 0 := by
  rw [← schurRaise_apply_eq_mul (K := K) x k g,
    ← schurRaise_apply_eq_mul (K := K) x k (fockExp (schurLowerSeq x) e g),
    ← schurRaise_apply_eq_mul (K := K) x (k - 1) (fockExp (schurLowerSeq x) (e - 1) g)]
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    have happ := LinearMap.congr_fun (schur_fockExp_exchange_two (K := K) x e k.toNat) g
    simp only [mul_apply_eq_comp, LinearMap.sub_apply] at happ; rw [happ]; congr 1
    by_cases hk1 : 0 ≤ k - 1
    · simp only [hk1, show 1 ≤ k.toNat by omega, true_and, ↓reduceIte,
        show k.toNat - 1 = (k - 1).toNat by omega]; split_ifs <;> simp [mul_apply_eq_comp]
    · simp [show ¬ 1 ≤ k.toNat by omega, show ¬ 1 ≤ k by omega]
  · simp [hk, show ¬ 1 ≤ k by omega]

private theorem schurLower_prod_hElem [DecidableEq X] (x : X) :
    ∀ (l : ℕ) (a : Fin l → ℤ) (e : ℕ),
      fockExp (schurLowerSeq (K := K) x) e (∏ i : Fin l, schurMode (K := K) x (a i) 1) =
        ((-1 : K) ^ e) • ∑ s ∈ Finset.powersetCard e (Finset.univ : Finset (Fin l)),
          ∏ i : Fin l, schurMode (K := K) x (a i - if i ∈ s then 1 else 0) 1
  | 0, _, 0 => by simp
  | 0, _, e + 1 => by
    have h0 : fockExp (schurLowerSeq (K := K) x) (e + 1) 1 = 0 :=
      (lowersColorWeight_schurLower x (e + 1)).apply_eq_zero (by simp)
    simp [h0]
  | _ + 1, _, 0 => by simp
  | l + 1, a, r + 1 => by
    rw [Fin.prod_univ_succ, schurLower_mul_hElem]
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    rw [schurLower_prod_hElem x l (fun i ↦ a i.succ) (r + 1),
      schurLower_prod_hElem x l (fun i ↦ a i.succ) r,
      mul_smul_comm, mul_smul_comm, Finset.mul_sum, Finset.mul_sum,
      sum_powersetCard_fin_succ l r, smul_add, sub_eq_add_neg, ← neg_smul, pow_succ (-1 : K),
      mul_neg_one]
    congr 2 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_ <;> rw [Fin.prod_univ_succ] <;> simp

private theorem schurMode_prod_hElem [DecidableEq X] (x : X) (m : ℤ) {l : ℕ} (a : Fin l → ℤ) :
    schurMode (K := K) x m (∏ i : Fin l, schurMode x (a i) 1) =
      ∑ s : Finset (Fin l), ((-1 : K) ^ s.card) •
        (schurMode (K := K) x (m + s.card) 1 *
          ∏ i : Fin l, schurMode (K := K) x (a i - if i ∈ s then 1 else 0) 1) := by
  set P := ∏ i : Fin l, schurMode (K := K) x (a i) 1
  set N := max l (colorDeg x P)
  rw [show schurMode (K := K) x m P = normalVertexMode (fockExp (schurRaiseSeq x))
      (fockExp (schurLowerSeq x)) x m P from rfl,
    normalVertexMode_apply_eq_sum_of_le (lowersColorWeight_schurLower x) m P
      (le_max_right l (colorDeg x P))]
  have hcongr : ∀ e ∈ Finset.range (N + 1),
      (if 0 ≤ m + (e : ℤ) then fockExp (schurRaiseSeq (K := K) x) (m + (e : ℤ)).toNat
        (fockExp (schurLowerSeq x) e P) else 0) =
      ∑ s ∈ Finset.powersetCard e (Finset.univ : Finset (Fin l)),
        ((-1 : K) ^ s.card) • (schurMode (K := K) x (m + s.card) 1 *
          ∏ i : Fin l, schurMode (K := K) x (a i - if i ∈ s then 1 else 0) 1) := fun e _ ↦ by
    rw [schurRaise_apply_eq_mul, schurLower_prod_hElem, mul_smul_comm, Finset.mul_sum,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl hcongr,
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1)) fun s _ ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (s.card_le_univ.trans (by simp))
        (Nat.lt_succ_of_le (le_max_left _ _)))]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s; simp [Finset.mem_powersetCard]

/-- Jacobi–Trudi / Vandermonde normal ordering for Bernstein–Jing Schur vertex operators:
$(S_{\mu_0}(x) \cdots S_{\mu_{l - 1}}(x))(1) = \det_{0 \le i, j < l}(S_{\mu_i - i + j}(x)(1))$. -/
theorem schurMode_ofFn_prod_vac [DecidableEq X] (x : X) (l : ℕ) (μ : Fin l → ℤ) :
    (List.ofFn (fun i ↦ schurMode (K := K) x (μ i))).prod 1 =
      Matrix.det (Matrix.of fun i j : Fin l ↦ schurMode x (μ i - (i : ℤ) + (j : ℤ)) 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    let S := schurMode (K := K) x
    let M (T : Finset (Fin l)) : Matrix (Fin l) (Fin l) (MvPolynomial (ℕ+ × X) K) :=
      Matrix.of fun i j ↦ S (μ i.succ - (i : ℤ) + (j : ℤ) - if j ∈ T then 1 else 0) 1
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ih (fun i ↦ μ i.succ),
      ← Matrix.det_transpose, Matrix.det_apply, map_sum]
    have hstep : ∀ σ : Equiv.Perm (Fin l),
        S (μ 0) (Equiv.Perm.sign σ • ∏ i : Fin l, (Matrix.of fun i j : Fin l ↦
            S (μ i.succ - (i : ℤ) + (j : ℤ)) 1).transpose (σ i) i) =
        ∑ T : Finset (Fin l), ((-1 : K) ^ T.card) • (S (μ 0 + T.card) 1 *
          (Equiv.Perm.sign σ • ∏ i : Fin l, (M T).transpose (σ i) i)) := fun σ ↦ by
      simp only [Matrix.transpose_apply, Matrix.of_apply, M, S]
      rw [LinearMap.map_smul_of_tower, schurMode_prod_hElem, Finset.smul_sum]
      refine Finset.sum_equiv (Equiv.finsetCongr σ) (by simp) fun s _ ↦ ?_
      have hm : ∀ i, σ i ∈ Equiv.finsetCongr σ s ↔ i ∈ s :=
        fun _ ↦ by simp [Equiv.finsetCongr_apply]
      simp only [show (Equiv.finsetCongr σ s).card = s.card by simp [Equiv.finsetCongr_apply], hm]
      rw [smul_comm (Equiv.Perm.sign σ), ← mul_smul_comm]
    rw [Finset.sum_congr rfl fun σ _ ↦ hstep σ, Finset.sum_comm,
      Finset.sum_congr rfl fun T _ ↦ by
        rw [← Finset.smul_sum, ← Finset.mul_sum, ← Matrix.det_apply, Matrix.det_transpose],
      Matrix.det_succ_row_zero]
    let initSeg (k : ℕ) : Finset (Fin l) := Finset.univ.filter fun j ↦ j.1 < k
    have hinit_card : ∀ k ≤ l, (initSeg k).card = k := fun k hk ↦ by
      induction k with
      | zero => simp [initSeg]
      | succ k ihk =>
        have heq : initSeg (k + 1) = insert ⟨k, hk⟩ (initSeg k) := by
          ext j; simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Fin.ext_iff]; omega
        rw [heq, Finset.card_insert_of_notMem (by simp [initSeg]), ihk (by omega)]
    have hinit_inj : Function.Injective (fun k : Fin (l + 1) ↦ initSeg k.1) := fun k₁ k₂ h ↦
      Fin.ext (by
        have hc := congrArg Finset.card h
        rwa [hinit_card k₁.1 (Nat.le_of_lt_succ k₁.2),
          hinit_card k₂.1 (Nat.le_of_lt_succ k₂.2)] at hc)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun k : Fin (l + 1) ↦ initSeg k.1))
        (Finset.subset_univ _) fun T _ hTnot ↦ by
      have hnotdown : ¬ ∀ (j : Fin l) (hj : j.1 + 1 < l), (⟨j.1 + 1, hj⟩ : Fin l) ∈ T → j ∈ T := by
        intro hdown
        have hstep_down : ∀ a b : Fin l, a.1 ≤ b.1 → b ∈ T → a ∈ T := fun a b hab hb ↦ by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
          induction d generalizing a with
          | zero => exact (Fin.ext (by omega) : a = b) ▸ hb
          | succ d ihd =>
            have hlt : a.1 + 1 < l := by omega
            exact hdown a hlt (ihd ⟨a.1 + 1, hlt⟩ (by simp; omega) (by simp; omega))
        have hTle : T.card ≤ l := T.card_le_univ.trans (by simp)
        have hT : T = initSeg T.card := by
          by_contra hne
          obtain ⟨b, hbT, hbn⟩ := Finset.not_subset.mp fun hsub ↦
            hne (Finset.eq_of_subset_of_card_le hsub (by rw [hinit_card T.card hTle]))
          simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hbn
          have hle := Finset.card_le_card (show initSeg (T.card + 1) ⊆ T from fun a ha ↦ by
            simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact hstep_down a b (by omega) hbT)
          rw [hinit_card (T.card + 1) (Nat.succ_le_of_lt (lt_of_le_of_lt hbn b.2))] at hle; omega
        exact hTnot (Finset.mem_image.mpr ⟨⟨T.card, Nat.lt_succ_of_le hTle⟩,
          Finset.mem_univ _, hT.symm⟩)
      push Not at hnotdown; rcases hnotdown with ⟨j, hj, hj1, hj0⟩
      have hdet0 : (M T).det = 0 := Matrix.det_zero_of_column_eq (i := j) (j := ⟨j.1 + 1, hj⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) fun i ↦ by
        simp only [M, Matrix.of_apply, hj0, hj1, ↓reduceIte, sub_zero, Nat.cast_add, Nat.cast_one]
        ring_nf
      rw [hdet0, mul_zero, smul_zero], Finset.sum_image fun _ _ _ _ h ↦ hinit_inj h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.of_apply, Fin.val_zero, Nat.cast_zero, sub_zero,
      hinit_card k.1 (Nat.le_of_lt_succ k.2)]
    rw [← smul_mul_assoc, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp only [map_pow, map_neg, map_one, mul_assoc]; congr 2
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [M, S, Matrix.of_apply, Matrix.submatrix_apply, initSeg, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hjk : j.1 < k.1
    · simp only [hjk, ↓reduceIte, Fin.succAbove_of_castSucc_lt k j hjk, Fin.val_succ,
        Fin.val_castSucc]; congr 2; push_cast; ring
    · simp only [hjk, ↓reduceIte, Fin.succAbove_of_le_castSucc k j (Nat.not_lt.mp hjk),
        Fin.val_succ]; congr 2; push_cast; ring

end SchurVertex

/-! ### Non-vacuity witness over `ℚ` -/

section Witnesses

/-- Concrete non-vacuity witness: applying `schurMode () 1` twice to the vacuum $1 \in
\mathbb{Q}[p_n]$ yields a nonzero degree-$2$ polynomial ($S_1(S_1(1)) = h_2 \neq 0$). -/
theorem schurMode_one_sq_vac_ne_zero :
    schurMode (K := ℚ) () 1 (schurMode () 1 1) ≠ 0 := by
  have h1 : schurMode (K := ℚ) () 1 1 = MvPolynomial.X ((1 : ℕ+), ()) := by
    rw [schurMode_vac]; simp [fockExp_succ, schurRaiseSeq, bosonCreate]
  have h2 : fockExp (schurLowerSeq (K := ℚ) ()) 1 (MvPolynomial.X ((1 : ℕ+), ())) = -1 := by
    simp [fockExp_succ, schurLowerSeq, show bosonDiff (K := ℚ) 1 () (MvPolynomial.X ((1, ()))) = 1
      by simp]
  have hdeg : colorDeg () (MvPolynomial.X ((1 : ℕ+), ()) : MvPolynomial (ℕ+ × Unit) ℚ) ≤ 1 :=
    (colorDeg_monomial_le (K := ℚ) () (Finsupp.single ((1 : ℕ+), ()) 1) 1).trans_eq
      (by rw [colorWeight_single]; rfl)
  rw [h1]; unfold schurMode
  rw [normalVertexMode_apply_eq_sum_of_le (lowersColorWeight_schurLower ()) 1 _ hdeg,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, add_zero, zero_le_one, ↓reduceIte, Int.toNat_one, fockExp_zero,
    one_apply_eq_self, Nat.cast_one, h2, map_neg]
  have hE1 : fockExp (schurRaiseSeq (K := ℚ) ()) 1 (MvPolynomial.X ((1 : ℕ+), ())) =
      MvPolynomial.X ((1 : ℕ+), ()) * MvPolynomial.X ((1 : ℕ+), ()) := by
    simp [fockExp_succ, schurRaiseSeq, bosonCreate]
  have hE2 : fockExp (schurRaiseSeq (K := ℚ) ()) 2 1 =
      (2⁻¹ : ℚ) • (MvPolynomial.X ((1 : ℕ+), ()) * MvPolynomial.X ((1 : ℕ+), ()) +
        MvPolynomial.X ((2 : ℕ+), ())) := by
    rw [fockExp_succ, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp [fockExp_succ, schurRaiseSeq, bosonCreate]
  intro hzero
  have hc := congrArg (fun p : MvPolynomial (ℕ+ × Unit) ℚ ↦
    p.coeff (Finsupp.single ((2 : ℕ+), ()) 1)) hzero
  simp only [show (0 : ℤ) ≤ 1 + 1 by omega, ↓reduceIte, show (1 + 1 : ℤ).toNat = 2 from rfl,
    hE1, hE2] at hc
  simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
    show Finsupp.single ((1 : ℕ+), ()) 1 + Finsupp.single ((1 : ℕ+), ()) 1 ≠
      Finsupp.single ((2 : ℕ+), ()) 1 from fun h ↦ by
      have := congrArg (fun f ↦ f ((2 : ℕ+), ())) h; simp at this] at hc

/-- Negative witness for `LowersColorWeight`: the creation operator `bosonCreate 1 ()`
raises color weight rather than lowering it, so it fails `LowersColorWeight () 1`. -/
theorem not_lowersColorWeight_bosonCreate :
    ¬ LowersColorWeight (K := ℚ) () 1 (bosonCreate 1 ()) := by
  intro h
  have h1 := h (1 : MvPolynomial (ℕ+ × Unit) ℚ)
  rw [bosonCreate_apply, mul_one] at h1
  have hmem : Finsupp.single ((1 : ℕ+), ()) 1 ∈
      (MvPolynomial.X ((1 : ℕ+), ()) : MvPolynomial (ℕ+ × Unit) ℚ).support := by
    rw [MvPolynomial.X, MvPolynomial.support_monomial]; simp
  have hle := h1 _ hmem
  have hwt : colorWeight () (Finsupp.single ((1 : ℕ+), ()) 1) = 1 := by
    rw [colorWeight_single]; rfl
  rw [hwt, colorDeg_one] at hle
  omega

end Witnesses

end BosonicVertex
