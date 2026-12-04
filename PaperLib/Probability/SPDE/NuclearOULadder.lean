/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear

/-!
# Nuclear Fréchet Hilbert–Schmidt Seminorm Ladders

Hilbert–Schmidt seminorm-ladder theorem on real nuclear Fréchet spaces, used in the construction
of generalized Ornstein–Uhlenbeck processes on strong duals. All results are proved under standard
Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.exists_nuclearOU_hilbert_ladder`: joint seminorm domination of
  continuous bilinear forms `B, Q₀` and a pointwise continuous family `S` of continuous linear
  operators on `[0, T]` composed with a continuous linear operator `A`, producing continuous
  Hilbert seminorms `h₀ ≤ h₁` with nuclear linking contraction
  `h₁.LocalCompletion →L[ℝ] h₀.LocalCompletion` and separable `h₁.LocalCompletion`.

## References

* H. H. Schaefer, *Topological Vector Spaces* (1971), Springer-Verlag,
  DOI `10.1007/978-1-4684-9928-5`.
* K. Itô, *Foundations of Stochastic Differential Equations in Infinite Dimensional Spaces* (1984),
  SIAM, DOI `10.1137/1.9781611970234`.
* R. A. Holley and D. W. Stroock, *Generalized Ornstein-Uhlenbeck Processes and Infinite Particle
  Branching Brownian Motions* (1978), Publ. Res. Inst. Math. Sci. **14**,
  DOI `10.2977/prims/1195188837`.
-/

public section

namespace PaperLib.ProbabilityTheory

section SeminormLadder

/-- **Nuclear Fréchet Hilbert–Schmidt seminorm ladder**: given a continuous linear operator `A`, a
family `S : ℝ → N →L[ℝ] N` of continuous linear operators such that `t ↦ S t x` is continuous on
`[0, T]` for every `x : N`, and continuous bilinear forms `B, Q₀ : N →L[ℝ] N →L[ℝ] ℝ` on a real
nuclear Fréchet space `N`, there exist continuous seminorms `p₀ ≤ p₁ ≤ h₀ ≤ h₁` with `h₀, h₁`
Hilbert, `p₀` bounding `Q₀` and `B`, `p₁` dominating `p₀ ∘ S r` and `p₀ ∘ S r ∘ A` uniformly on
`[0, T]`, nuclear linking map `h₁.LocalCompletion →L[ℝ] h₀.LocalCompletion`, and separable
`h₁.LocalCompletion`. -/
theorem exists_nuclearOU_hilbert_ladder
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [hF : IsFrechetSpace ℝ N] [hN : IsNuclearSpace ℝ N]
    {T : ℝ} {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Icc (0 : ℝ) T))
    (B Q₀ : N →L[ℝ] N →L[ℝ] ℝ) :
    ∃ (p₀ p₁ h₀ h₁ : Seminorm ℝ N) (_ : Continuous p₀) (_ : Continuous p₁)
      (_ : Continuous h₀) (_ : Continuous h₁)
      (_ : p₀ ≤ p₁) (_ : p₁ ≤ h₀) (hh01 : h₀ ≤ h₁),
      (∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) ∧
      (∀ x y : N, |B x y| ≤ p₀ x * p₀ y) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ p₁ x ∧ p₀ (S r (A x)) ≤ p₁ x) ∧
      h₀.IsHilbert ∧ h₁.IsHilbert ∧
      Seminorm.localLinkingOfLe hh01 ∈
        TauCeti.nuclearOperators ℝ h₁.LocalCompletion h₀.LocalCompletion ∧
      TopologicalSpace.SeparableSpace h₁.LocalCompletion := by
  have hN_unif : IsUniformAddGroup N := hF.isUniformAddGroup
  have hN_poly : PolynormableSpace ℝ N := hF.polynormableSpace
  obtain ⟨pQ, hpQ_cont, hpQ⟩ := PaperLib.exists_seminorm_bound_bilinear Q₀
  obtain ⟨pB, hpB_cont, hpB⟩ := PaperLib.exists_seminorm_bound_bilinear B
  let p₀ : Seminorm ℝ N := pQ ⊔ pB
  have hp₀_cont : Continuous p₀ := hpQ_cont.sup hpB_cont
  have hp₀Q : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y := fun x y ↦ by
    have hQ := Real.norm_eq_abs (Q₀ x y) ▸ hpQ x y
    exact hQ.trans (mul_le_mul (le_sup_left (a := pQ) (b := pB) x)
      (le_sup_left (a := pQ) (b := pB) y) (apply_nonneg _ _) (apply_nonneg _ _))
  have hp₀B : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y := fun x y ↦ by
    have hB := Real.norm_eq_abs (B x y) ▸ hpB x y
    exact hB.trans (mul_le_mul (le_sup_right (a := pQ) (b := pB) x)
      (le_sup_right (a := pQ) (b := pB) y) (apply_nonneg _ _) (apply_nonneg _ _))
  obtain ⟨q, hq_cont, hq_dom⟩ :=
    PaperLib.IsFrechetSpace.exists_seminorm_le_of_continuousOn_isCompact
      isCompact_Icc hScont hp₀_cont
  let p₁ : Seminorm ℝ N := p₀ ⊔ q ⊔ q.comp A.toLinearMap
  have hp₁_cont : Continuous p₁ := (hp₀_cont.sup hq_cont).sup (hq_cont.comp A.continuous)
  have hp01 : p₀ ≤ p₁ := (le_sup_left (a := p₀) (b := q)).trans le_sup_left
  have hp₁_dom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ p₁ x ∧ p₀ (S r (A x)) ≤ p₁ x :=
    fun r hr x ↦
      ⟨(hq_dom r hr x).trans (((le_sup_right (a := p₀) (b := q)).trans le_sup_left) x),
        (hq_dom r hr (A x)).trans ((le_sup_right (a := p₀ ⊔ q) (b := q.comp A.toLinearMap)) x)⟩
  obtain ⟨h₀, h₁, hh₀_cont, hh₁_cont, hp1h0, hh01, hh₀_hilb, hh₁_hilb, hnuc, hsep⟩ :=
    PaperLib.IsNuclearSpace.exists_hilbert_nuclear_pair hp₁_cont
  exact ⟨p₀, p₁, h₀, h₁, hp₀_cont, hp₁_cont, hh₀_cont, hh₁_cont, hp01, hp1h0, hh01,
    hp₀Q, hp₀B, hp₁_dom, hh₀_hilb, hh₁_hilb, hnuc, hsep⟩

example : Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    ∃ (p₀ p₁ h₀ h₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : Continuous p₀) (_ : Continuous p₁) (_ : Continuous h₀) (_ : Continuous h₁)
      (_ : p₀ ≤ p₁) (_ : p₁ ≤ h₀) (hh01 : h₀ ≤ h₁),
      (∀ x y : EuclideanSpace ℝ (Fin 2), |((2 : ℝ) • innerSL ℝ) x y| ≤ p₀ x * p₀ y) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), |innerSL ℝ x y| ≤ p₀ x * p₀ y) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 2),
        p₀ (((1 + r) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x) ≤ p₁ x ∧
        p₀ (((1 + r) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x)) ≤ p₁ x) ∧
      h₀.IsHilbert ∧ h₁.IsHilbert ∧
      Seminorm.localLinkingOfLe hh01 ∈
        TauCeti.nuclearOperators ℝ h₁.LocalCompletion h₀.LocalCompletion ∧
      TopologicalSpace.SeparableSpace h₁.LocalCompletion := by
  have hF : IsFrechetSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsFrechetSpace.of_normed
  have hN : IsNuclearSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsNuclearSpace.of_finiteDimensional
  exact ⟨inferInstance, exists_nuclearOU_hilbert_ladder (T := 1)
    (A := (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    (S := fun t : ℝ ↦ (1 + t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    (fun _ ↦ by fun_prop) (innerSL ℝ) ((2 : ℝ) • innerSL ℝ)⟩

end SeminormLadder

end PaperLib.ProbabilityTheory
