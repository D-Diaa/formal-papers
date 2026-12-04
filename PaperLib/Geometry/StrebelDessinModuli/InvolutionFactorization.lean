module

public import PaperLib.Geometry.StrebelDessinModuli.SubdivisionBelyiBridge

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

/-!
# Free-Involution Quadratic Factorization of Sphere Analytic Belyi Pairs

This module supplies the three (under standard Lean axioms) ingredients for the Grothendieck–Belyi
free-involution
factorization theorem on the Riemann sphere `OnePoint ℂ`:

1. Lifting a free involution `τ : Γ.Iso Γ` of a connected bipartite ribbon graph `Γ` along the
   Grothendieck–Belyi bijection to a nontrivial involutive automorphism `σ : P.Iso P` of the
   corresponding analytic Belyi pair `P`.
2. Conjugating any nontrivial biholomorphic involution `φ` of `OnePoint ℂ` by an element
   `g ∈ GL (Fin 2) ℂ` so that `φ (g • z) = g • (-z)` for all `z : ℂ`.
3. Algebraically descending any even sphere Belyi map `F (-z) = F z` through the squaring map
   `z ↦ z ^ 2` via `MeromorphicFunction.ratFuncEquiv`, producing a sphere analytic Belyi pair `Q`
   with `2 * degree Q.β = degree P.β`.

## Main declarations

* `TauCeti.RiemannSurface.exists_belyi_involution_of_ribbonGraph_freeInvolution`: lifts a free
  involution of a connected bipartite ribbon graph `Γ` to a nontrivial order-`2` automorphism of
  the corresponding analytic Belyi pair `P`.
* `TauCeti.RiemannSurface.exists_mobius_conj_neg_of_involution`: conjugates any nontrivial
  biholomorphic involution of `OnePoint ℂ` to `z ↦ -z` by an element of `GL (Fin 2) ℂ`.
* `TauCeti.RiemannSurface.exists_factor_through_sq_of_even_belyi`: factors an even sphere Belyi
  map through `z ↦ z ^ 2` as an analytic Belyi pair of half the degree.
-/

@[expose] public section

open Filter Function OnePoint Polynomial Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

/-! ### 1. Lifting a ribbon-graph free involution to a Belyi-pair involution -/

/-- Lift a free involution `τ : Γ.Iso Γ` of a connected bipartite ribbon graph `Γ` along the
Grothendieck–Belyi bijection to a nontrivial order-`2` automorphism `σ : P.Iso P` of the
corresponding analytic Belyi pair `P`. -/
theorem exists_belyi_involution_of_ribbonGraph_freeInvolution
    (P : AnalyticBelyiPair.{0}) (Γ : BipartiteRibbonGraph.{0})
    (hcard : Fintype.card Γ.E = degree P.β) (hconn : Γ.IsConnected)
    (hcorr : AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph (degree P.β)
      (Quotient.mk (AnalyticBelyiPair.isoSetoid.{0} (degree P.β)) ⟨P, rfl⟩) =
      Quotient.mk (BipartiteRibbonGraph.connectedIsoSetoid.{0} (degree P.β))
        ⟨⟨Γ, hcard⟩, hconn⟩)
    (hinv : ∃ τ : Γ.Iso Γ, Γ.IsFreeInvolution τ) :
    ∃ σ : P.Iso P, σ * σ = 1 ∧ σ ≠ 1 := by
  obtain ⟨τ, hτ⟩ := hinv
  have hτ_iff := (Γ.isFreeInvolution_iff τ).mp hτ
  have hτ_sq : (τ : Γ.Aut) * τ = 1 := by
    apply BipartiteRibbonGraph.Iso.ext
    rw [BipartiteRibbonGraph.Aut.mul_edge, BipartiteRibbonGraph.Aut.one_edge]
    exact Equiv.ext fun e ↦ hτ_iff.1 e
  have hτ_ne : (τ : Γ.Aut) ≠ 1 := by
    intro h1
    have ⟨hnonempty, _⟩ := (BipartiteRibbonGraph.isConnected_def (Γ := Γ)).mp hconn
    obtain ⟨e₀⟩ := hnonempty
    have heq := congrArg (fun f : Γ.Aut ↦ f.edge e₀) h1
    rw [BipartiteRibbonGraph.Aut.one_edge] at heq
    exact hτ_iff.2 e₀ heq
  have hclass : AnalyticBelyiPair.isoClassEquivConnectedIsoClass (degree P.β)
      (Quotient.mk (AnalyticBelyiPair.isoSetoid.{0} (degree P.β)) ⟨P, rfl⟩) =
      BipartiteRibbonGraph.connectedIsoClassEquiv.{0} (degree P.β)
        (Quotient.mk (BipartiteRibbonGraph.connectedIsoSetoid.{0} (degree P.β))
          ⟨⟨Γ, hcard⟩, hconn⟩) := by
    have h := congrArg (BipartiteRibbonGraph.connectedIsoClassEquiv.{0} (degree P.β)) hcorr
    rw [AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph_def, Equiv.trans_apply,
      Equiv.apply_symm_apply] at h
    exact h
  obtain ⟨νP⟩ := P.nonempty_restrict_preimage_singleton_equiv ThricePuncturedSphere.basePt
  let νΓ : Γ.E ≃ Fin (degree P.β) := Fintype.equivFinOfCardEq hcard
  rw [AnalyticBelyiPair.isoClassEquivConnectedIsoClass_mk ⟨P, rfl⟩ νP,
    BipartiteRibbonGraph.connectedIsoClassEquiv_mk ⟨⟨Γ, hcard⟩, hconn⟩ νΓ] at hclass
  have hequiv : PermutationTriple.Equivalent
      (Γ.toPermutationTriple νΓ)
      (P.isCoveringMap_restrict.monodromyTriple νP) := by
    have hfor := congrArg ConnectedIsoClass.forget hclass.symm
    rw [ConnectedIsoClass.forget_mk, ConnectedIsoClass.forget_mk,
      PermutationTriple.IsoClass.mk_eq_mk_iff] at hfor
    exact hfor
  obtain ⟨ρ, hρ⟩ := PermutationTriple.equivalent_iff_exists_smul_eq.mp hequiv
  let e1 : Γ.Aut ≃* (Γ.toPermutationTriple νΓ).automorphismGroup :=
    Γ.autEquivAutomorphismGroup νΓ
  have hsub : (P.isCoveringMap_restrict.monodromyTriple νP).automorphismGroup =
      (Γ.toPermutationTriple νΓ).automorphismGroup.map (MulAut.conj ρ).toMonoidHom := by
    rw [← hρ, PermutationTriple.automorphismGroup_smul]
  let e2 : (Γ.toPermutationTriple νΓ).automorphismGroup ≃*
      (P.isCoveringMap_restrict.monodromyTriple νP).automorphismGroup :=
    (Subgroup.equivMapOfInjective (Γ.toPermutationTriple νΓ).automorphismGroup
      (MulAut.conj ρ).toMonoidHom (MulAut.conj ρ).injective).trans
      (MulEquiv.subgroupCongr hsub.symm)
  let e3 : (P.isCoveringMap_restrict.monodromyTriple νP).automorphismGroup ≃* P.Iso P :=
    (P.isoMulEquivAutomorphismGroup νP).symm
  let Φ : Γ.Aut ≃* P.Iso P := (e1.trans e2).trans e3
  refine ⟨Φ τ, ?_, ?_⟩
  · rw [← map_mul, hτ_sq, map_one]
  · intro h1
    exact hτ_ne (Φ.injective (h1.trans (map_one Φ).symm))

/-! ### 2. Conjugating a nontrivial biholomorphic involution of `OnePoint ℂ` to `z ↦ -z` -/

private noncomputable def negGL2 : GL (Fin 2) ℂ :=
  mkGL2 (-1) 0 0 1 (by norm_num)

private theorem negGL2_smul_coe (z : ℂ) :
    negGL2 • (z : OnePoint ℂ) = ((-z : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [negGL2]

/-- Any nontrivial biholomorphic involution `φ` of the Riemann sphere `OnePoint ℂ` can be
conjugated by some Möbius transformation `g ∈ GL (Fin 2) ℂ` to `z ↦ -z`. -/
theorem exists_mobius_conj_neg_of_involution
    (φ : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (hφ_sq : ∀ x : OnePoint ℂ, φ (φ x) = x) (hφ_ne : ∃ x : OnePoint ℂ, φ x ≠ x) :
    ∃ g : GL (Fin 2) ℂ, ∀ z : ℂ, φ (g • (z : OnePoint ℂ)) = g • ((-z : ℂ) : OnePoint ℂ) := by
  obtain ⟨M, hM⟩ := φ.exists_coe_eq_smul (by simp)
  have hM_apply : ∀ x : OnePoint ℂ, φ x = M • x := fun x ↦ congrFun hM x
  have hM_sq : ∀ x : OnePoint ℂ, M • (M • x) = x := fun x ↦ by
    simpa only [hM_apply] using hφ_sq x
  have hM_ne : ∃ x : OnePoint ℂ, M • x ≠ x := by
    obtain ⟨x, hx⟩ := hφ_ne; exact ⟨x, by rwa [← hM_apply]⟩
  set a : ℂ := M 0 0
  set b : ℂ := M 0 1
  set c : ℂ := M 1 0
  set d : ℂ := M 1 1
  have hdet : a * d - b * c ≠ 0 := by
    have hd := M.det_ne_zero
    rwa [Matrix.det_fin_two] at hd
  suffices ∃ (g : GL (Fin 2) ℂ) (u : ℂˣ),
      M * g = Matrix.GeneralLinearGroup.scalar (Fin 2) u * g * negGL2 by
    obtain ⟨g, u, hgu⟩ := this
    refine ⟨g, fun z ↦ ?_⟩
    rw [hM_apply, ← mul_smul, hgu, mul_smul, mul_smul, negGL2_smul_coe,
      TauCeti.scalar_smul_onePoint_eq_self]
  by_cases hc : c = 0
  · -- Affine case: `M • ∞ = ∞`, so `M • z = (a/d) z + b/d`; involution + nontrivial gives `a = -d`.
    have hd0 : d ≠ 0 := fun h ↦ hdet (by simp [h, hc])
    have hM_coe : ∀ z : ℂ, M • (z : OnePoint ℂ) = (((a * z + b) / d : ℂ) : OnePoint ℂ) := fun z ↦ by
      rw [OnePoint.smul_some_eq_ite]
      simp only [a, b, c, d, hc, zero_mul, zero_add, hd0, ↓reduceIte]
    have hsq0 : (a * (b / d) + b) / d = 0 := by
      have h0 := hM_sq ((0 : ℂ) : OnePoint ℂ)
      rw [hM_coe, mul_zero, zero_add, hM_coe] at h0
      exact OnePoint.coe_injective h0
    have hsq1 : (a * ((a + b) / d) + b) / d = 1 := by
      have h1 := hM_sq ((1 : ℂ) : OnePoint ℂ)
      rw [hM_coe, mul_one, hM_coe] at h1
      exact OnePoint.coe_injective h1
    have hsq0' : a * b + b * d = 0 := by
      have h := congrArg (· * d * d) hsq0
      field_simp [hd0] at h
      linear_combination h
    have hsq1' : a ^ 2 + a * b + b * d = d ^ 2 := by
      have h := congrArg (· * d * d) hsq1
      field_simp [hd0] at h
      linear_combination h
    have ha_sq : a ^ 2 = d ^ 2 := by linear_combination hsq1' - hsq0'
    have ha_eq : a = -d := by
      have hfac : (a - d) * (a + d) = 0 := by linear_combination ha_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exfalso
        have had : a = d := sub_eq_zero.mp h1
        have hb0 : b = 0 := by
          have : (2 * d) * b = 0 := by linear_combination hsq0' - b * had
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hd0)
        obtain ⟨x, hx⟩ := hM_ne
        induction x using OnePoint.rec with
        | infty => exact hx (OnePoint.smul_infty_eq_self_iff.mpr hc)
        | coe z =>
          apply hx
          rw [hM_coe, had, hb0, add_zero, mul_div_cancel_left₀ _ hd0]
      · exact eq_neg_of_add_eq_zero_left h2
    let g : GL (Fin 2) ℂ := mkGL2 1 (b / (2 * d)) 0 1 (by norm_num)
    refine ⟨g, Units.mk0 d hd0, Units.ext ?_⟩
    have h00 : M 0 0 = -d := ha_eq
    have h01 : -(d * (b / (2 * d))) + M 0 1 = d * (b / (2 * d)) := by
      change -(d * (b / (2 * d))) + b = d * (b / (2 * d)); field_simp [hd0]; ring
    have h10 : M 1 0 = 0 := hc
    have h11 : M 1 1 = d := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, negGL2, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, h00, h01, h10, h11]
  · -- Non-affine case: `M • ∞ = a / c`, so `M • (a / c) = ∞`, forcing `a + d = 0`.
    have hMinf : M • (∞ : OnePoint ℂ) = ((a / c : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.smul_infty_eq_ite]
      simp only [a, c, hc, ↓reduceIte]
    have hMinf_sq : M • ((a / c : ℂ) : OnePoint ℂ) = ∞ := by
      rw [← hMinf, hM_sq]
    have htrace : a + d = 0 := by
      rw [OnePoint.smul_some_eq_ite] at hMinf_sq
      by_cases hden : c * (a / c) + d = 0
      · rwa [mul_div_cancel₀ a hc] at hden
      · simp only [c, d, hden, ↓reduceIte] at hMinf_sq
        exact absurd hMinf_sq (OnePoint.coe_ne_infty _)
    have hd_eq : d = -a := eq_neg_of_add_eq_zero_right htrace
    have hΔ_ne : a ^ 2 + b * c ≠ 0 := by
      intro h0
      apply hdet
      rw [hd_eq]
      linear_combination -h0
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 + b * c) (by norm_num : 0 < 2)
    have hs0 : s ≠ 0 := fun h ↦ hΔ_ne (by rw [← hs, h]; norm_num)
    have hdet_g : (a - s) * c - (a + s) * c ≠ 0 := by
      have hfact : (a - s) * c - (a + s) * c = -(2 * s * c) := by ring
      rw [hfact]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hs0) hc)
    let g : GL (Fin 2) ℂ := mkGL2 (a - s) (a + s) c c hdet_g
    refine ⟨g, Units.mk0 s hs0, Units.ext ?_⟩
    have h00 : M 0 0 * (a - s) + M 0 1 * c = -(s * (a - s)) := by
      change a * (a - s) + b * c = -(s * (a - s)); linear_combination -hs
    have h01 : M 0 0 * (a + s) + M 0 1 * c = s * (a + s) := by
      change a * (a + s) + b * c = s * (a + s); linear_combination -hs
    have h10 : M 1 0 * (a - s) + M 1 1 * c = -(s * c) := by
      change c * (a - s) + d * c = -(s * c); rw [hd_eq]; ring
    have h11 : M 1 0 * (a + s) + M 1 1 * c = s * c := by
      change c * (a + s) + d * c = s * c; rw [hd_eq]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, negGL2, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, h00, h01, h10, h11]

/-! ### 3. Algebraic descent of an even sphere Belyi map through `z ↦ z ^ 2` -/

private theorem coeff_comp_neg_X (A : ℂ[X]) (n : ℕ) :
    (A.comp (-X)).coeff n = (-1 : ℂ) ^ n * A.coeff n := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial k c =>
    have hneg1 : (-1 : ℂ[X]) ^ k = Polynomial.C ((-1 : ℂ) ^ k) := by simp
    rw [Polynomial.monomial_comp, neg_pow, hneg1, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · simp [hkn]

private theorem sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), f i = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

private theorem exists_comp_X_sq_of_comp_neg_X {A : ℂ[X]} (hA : A.comp (-X) = A) :
    ∃ B : ℂ[X], B.comp (X ^ 2) = A := by
  refine ⟨∑ k ∈ Finset.range (A.natDegree + 1), Polynomial.C (A.coeff (2 * k)) * X ^ k, ?_⟩
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
    ← Polynomial.coe_evalRingHom, map_sum]
  have hodd : ∀ m : ℕ, Odd m → A.coeff m = 0 := by
    intro m ⟨k, hk⟩
    have hcoeff := congrArg (fun P : ℂ[X] ↦ P.coeff m) hA
    rw [coeff_comp_neg_X, hk, pow_add, pow_mul] at hcoeff
    norm_num at hcoeff
    have h2 : (2 : ℂ) * A.coeff (2 * k + 1) = 0 := by linear_combination -hcoeff
    rw [hk]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [Polynomial.eval_eq_sum_range]
  have hsplit : ∑ i ∈ Finset.range (A.natDegree + 1), A.coeff i * z ^ i =
      ∑ k ∈ Finset.range (A.natDegree + 1), A.coeff (2 * k) * (z ^ 2) ^ k := by
    have hext : ∑ i ∈ Finset.range (2 * (A.natDegree + 1)), A.coeff i * z ^ i =
        ∑ i ∈ Finset.range (A.natDegree + 1), A.coeff i * z ^ i := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [← hext, sum_range_two_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hodd (2 * k + 1) ⟨k, rfl⟩, zero_mul, add_zero, ← pow_mul]
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]

/-- Factor an even analytic Belyi map `z ↦ P.β (e.symm (g • z))` on `OnePoint ℂ` through the
squaring map `z ↦ z ^ 2` via an analytic Belyi pair `Q` on `OnePoint ℂ` of half the degree. -/
theorem exists_factor_through_sq_of_even_belyi
    (P : AnalyticBelyiPair.{0}) (e : P.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (g : GL (Fin 2) ℂ)
    (heven : ∀ z : ℂ, P.β (e.symm (g • ((-z : ℂ) : OnePoint ℂ))) =
      P.β (e.symm (g • (z : OnePoint ℂ)))) :
    ∃ (Q : AnalyticBelyiPair.{0})
      (eQ : Q.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ),
      2 * degree Q.β = degree P.β ∧
      ∀ z : ℂ, P.β (e.symm (g • (z : OnePoint ℂ))) =
        Q.β (eQ.symm ((z ^ 2 : ℂ) : OnePoint ℂ)) := by
  let ψ : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ P.X := (mobiusDiffeomorph g).trans e.symm
  have hψ_apply : ∀ x : OnePoint ℂ, ψ x = e.symm (g • x) := fun _ ↦ rfl
  have hψ_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ := ψ.contMDiff.mdifferentiable (by simp)
  have hψ_nonconst : ∃ x x' : OnePoint ℂ, ψ x ≠ ψ x' :=
    ⟨(0 : ℂ), (1 : ℂ), fun h ↦ by simpa using ψ.injective h⟩
  let ψ_fin : FiniteHolomorphicMap (OnePoint ℂ) P.X :=
    FiniteHolomorphicMap.ofMDifferentiable hψ_md hψ_nonconst
  have hψ_fin_coe : ⇑ψ_fin = ⇑ψ := FiniteHolomorphicMap.coe_ofMDifferentiable hψ_md hψ_nonconst
  let F_fin : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) := P.β.comp ψ_fin
  have hF_apply : ∀ x : OnePoint ℂ, F_fin x = P.β (e.symm (g • x)) := fun x ↦ by
    simp [F_fin, hψ_fin_coe, hψ_apply]
  have hF_ne_infty : (⇑F_fin : OnePoint ℂ → OnePoint ℂ) ≠ fun _ ↦ ∞ := by
    intro h
    obtain ⟨x, x', hne⟩ := F_fin.nonconstant
    exact hne ((congrFun h x).trans (congrFun h x').symm)
  let F_mero : MeromorphicFunction (OnePoint ℂ) :=
    { toFun := F_fin
      mdifferentiable' := F_fin.holomorphic
      ne_infty' := hF_ne_infty }
  -- Express `F_mero` as a rational function `p / q` via `MeromorphicFunction.ratFuncEquiv`.
  let r : RatFunc ℂ := MeromorphicFunction.ratFuncEquiv.symm F_mero
  have hr_eq : MeromorphicFunction.ratFuncEquiv r = F_mero :=
    MeromorphicFunction.ratFuncEquiv.apply_symm_apply F_mero
  set p : ℂ[X] := r.num
  set q : ℂ[X] := r.denom
  have hq_ne : q ≠ 0 := r.denom_ne_zero
  let q' : ℂ[X] := q.comp (-X)
  have hq'_comp : q'.comp (-X) = q := by
    simp only [q', Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
      Polynomial.comp_X]
  have hq'_ne : q' ≠ 0 := fun h ↦ hq_ne (by rw [← hq'_comp, h, Polynomial.zero_comp])
  -- From `F(-z) = F(z)` where `q(z) ≠ 0` and `q(-z) ≠ 0`, deduce `p * q' = p.comp (-X) * q`.
  have hpq_symm : p * q' = p.comp (-X) * q := by
    by_contra hne
    let S : ℂ[X] := p * q' - p.comp (-X) * q
    have hS_ne : S ≠ 0 := sub_ne_zero.mpr hne
    let bad : Finset ℂ := S.roots.toFinset ∪ q.roots.toFinset ∪ q'.roots.toFinset
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset bad
    have hzS : S.eval z ≠ 0 := fun h ↦ hz (Finset.mem_union_left _ (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hS_ne).mpr h))))
    have hzq : q.eval z ≠ 0 := fun h ↦ hz (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h))))
    have hzq' : q.eval (-z) ≠ 0 := fun h ↦ hz (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq'_ne).mpr
        (by simpa [q', Polynomial.IsRoot, Polynomial.eval_comp] using h))))
    have hval_z : F_mero (z : OnePoint ℂ) = ↑(p.eval z / q.eval z) := by
      rw [← hr_eq, MeromorphicFunction.ratFuncEquiv_apply_coe r hzq,
        RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]
    have hval_negz : F_mero ((-z : ℂ) : OnePoint ℂ) = ↑(p.eval (-z) / q.eval (-z)) := by
      rw [← hr_eq, MeromorphicFunction.ratFuncEquiv_apply_coe r hzq',
        RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]
    have heq_div : p.eval (-z) / q.eval (-z) = p.eval z / q.eval z := by
      apply OnePoint.coe_injective
      rw [← hval_negz, ← hval_z]
      change F_fin ((-z : ℂ) : OnePoint ℂ) = F_fin (z : OnePoint ℂ)
      rw [hF_apply, hF_apply, heven z]
    apply hzS
    simp only [S, q', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_neg, Polynomial.eval_X]
    rw [div_eq_div_iff hzq' hzq] at heq_div
    linear_combination -heq_div
  -- Symmetrize numerator and denominator to even polynomials `N`, `D`, then halve them.
  let N : ℂ[X] := p * q'
  let D : ℂ[X] := q * q'
  have hN_even : N.comp (-X) = N := by
    change (p * q').comp (-X) = p * q'
    rw [Polynomial.mul_comp, hq'_comp, hpq_symm]
  have hD_even : D.comp (-X) = D := by
    change (q * q').comp (-X) = q * q'
    rw [Polynomial.mul_comp, hq'_comp, mul_comm]
  obtain ⟨Ntilde, hNtilde⟩ := exists_comp_X_sq_of_comp_neg_X hN_even
  obtain ⟨Dtilde, hDtilde⟩ := exists_comp_X_sq_of_comp_neg_X hD_even
  -- Define the quotient meromorphic function `G_mero` on `OnePoint ℂ`.
  let G_mero : MeromorphicFunction (OnePoint ℂ) :=
    Polynomial.aeval MeromorphicFunction.coordinate Ntilde /
      Polynomial.aeval MeromorphicFunction.coordinate Dtilde
  -- Verify `G_mero ∘ sq = F_mero` via `MeromorphicFunction.comapₐ`.
  let sq : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) :=
    FiniteHolomorphicMap.spherePow (n := 2) (by decide)
  have hsq_coe : ⇑sq = OnePoint.map (fun z : ℂ ↦ z ^ 2) :=
    FiniteHolomorphicMap.coe_spherePow (n := 2) (by decide)
  have hsq_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑sq) := sq.holomorphic
  have hsq_ne : ∃ x₁ x₂ : OnePoint ℂ, sq x₁ ≠ sq x₂ := sq.nonconstant
  let Φ : MeromorphicFunction (OnePoint ℂ) →ₐ[ℂ] MeromorphicFunction (OnePoint ℂ) :=
    MeromorphicFunction.comapₐ (⇑sq) hsq_md hsq_ne
  have hΦ_coord : Φ MeromorphicFunction.coordinate = MeromorphicFunction.coordinate ^ 2 := by
    apply MeromorphicFunction.ext
    have hfun : (⇑(Φ MeromorphicFunction.coordinate) : OnePoint ℂ → OnePoint ℂ) =
        ⇑(MeromorphicFunction.coordinate ^ 2) := by
      apply OnePoint.denseRange_coe.equalizer
        (Φ MeromorphicFunction.coordinate).mdifferentiable.continuous
        (MeromorphicFunction.coordinate ^ 2).mdifferentiable.continuous
      funext z
      simp only [Function.comp_apply, Φ, MeromorphicFunction.comapₐ_apply,
        MeromorphicFunction.comap_apply, MeromorphicFunction.coordinate_apply, hsq_coe,
        OnePoint.map_some,
        MeromorphicFunction.pow_apply_of_eq_coe (MeromorphicFunction.coordinate_apply z) 2]
    exact congrFun hfun
  have hΦ_aeval : ∀ B : ℂ[X],
      Φ (Polynomial.aeval MeromorphicFunction.coordinate B) =
        Polynomial.aeval MeromorphicFunction.coordinate (B.comp (X ^ 2)) := fun B ↦ by
    rw [← Polynomial.aeval_algHom_apply, hΦ_coord, Polynomial.aeval_comp, map_pow,
      Polynomial.aeval_X]
  have hq'_aeval_ne : Polynomial.aeval MeromorphicFunction.coordinate q' ≠ 0 := by
    rw [← MeromorphicFunction.ratFuncEquiv_algebraMap]
    intro h0
    have h1 := MeromorphicFunction.ratFuncEquiv.injective (h0.trans (map_zero _).symm)
    exact hq'_ne (RatFunc.algebraMap_injective ℂ (h1.trans (map_zero _).symm))
  have hΦ_G : Φ G_mero = F_mero := by
    calc
      Φ G_mero
          = Φ (Polynomial.aeval MeromorphicFunction.coordinate Ntilde) /
              Φ (Polynomial.aeval MeromorphicFunction.coordinate Dtilde) := map_div₀ Φ _ _
      _ = Polynomial.aeval MeromorphicFunction.coordinate N /
            Polynomial.aeval MeromorphicFunction.coordinate D := by
        rw [hΦ_aeval Ntilde, hΦ_aeval Dtilde, hNtilde, hDtilde]
      _ = (Polynomial.aeval MeromorphicFunction.coordinate p *
            Polynomial.aeval MeromorphicFunction.coordinate q') /
            (Polynomial.aeval MeromorphicFunction.coordinate q *
              Polynomial.aeval MeromorphicFunction.coordinate q') := by
        simp only [N, D, map_mul]
      _ = Polynomial.aeval MeromorphicFunction.coordinate p /
            Polynomial.aeval MeromorphicFunction.coordinate q :=
        mul_div_mul_right _ _ hq'_aeval_ne
      _ = MeromorphicFunction.ratFuncEquiv
            (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) := by
        rw [map_div₀, MeromorphicFunction.ratFuncEquiv_algebraMap,
          MeromorphicFunction.ratFuncEquiv_algebraMap]
      _ = F_mero := by rw [RatFunc.num_div_denom r, hr_eq]
  have hF_mero_apply : ∀ x : OnePoint ℂ, F_mero x = F_fin x := fun _ ↦ rfl
  have hG_comp : ∀ x : OnePoint ℂ, G_mero (sq x) = F_fin x := fun x ↦ by
    have hx := congrArg (fun f : MeromorphicFunction (OnePoint ℂ) ↦ f x) hΦ_G
    rw [← hF_mero_apply x]
    simpa only [Φ, MeromorphicFunction.comapₐ_apply, MeromorphicFunction.comap_apply] using hx
  -- Build `G_fin : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)` and check branch values/degree.
  have hG_nonconst : ∃ y₁ y₂ : OnePoint ℂ, G_mero y₁ ≠ G_mero y₂ := by
    obtain ⟨x₁, x₂, hne⟩ := F_fin.nonconstant
    exact ⟨sq x₁, sq x₂, by rwa [hG_comp, hG_comp]⟩
  let G_fin : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) :=
    FiniteHolomorphicMap.ofMDifferentiable G_mero.mdifferentiable hG_nonconst
  have hG_fin_coe : ⇑G_fin = ⇑G_mero :=
    FiniteHolomorphicMap.coe_ofMDifferentiable G_mero.mdifferentiable hG_nonconst
  have hGsq_eq : G_fin.comp sq = F_fin := by
    apply FiniteHolomorphicMap.ext; intro x
    simp only [FiniteHolomorphicMap.coe_comp, Function.comp_apply, hG_fin_coe, hG_comp]
  -- `ψ_fin` is a biholomorphism, hence has empty branch values and degree `1`.
  have hψ_mult : ∀ x : OnePoint ℂ, localMultiplicity ψ_fin x = 1 := fun x ↦ by
    rw [localMultiplicity_eq_one_iff (Filter.Eventually.of_forall fun y ↦ ψ_fin.holomorphic y)]
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    rw [hψ_fin_coe]
    exact ψ.injective.injOn
  have hψ_branch : ψ_fin.branchValues = ∅ := by
    ext y
    simp only [Set.mem_empty_iff_false, iff_false, FiniteHolomorphicMap.mem_branchValues_iff]
    rintro ⟨x, -, hx⟩
    rw [hψ_mult x] at hx
    omega
  have hψ_deg : degree ψ_fin = 1 := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (OnePoint ℂ))
    rw [degree_eq_fiber_sum ψ_fin (ψ_fin x₀)]
    have hfib : (ψ_fin.finite_fiber (ψ_fin x₀)).toFinset = {x₀} := by
      ext x
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_singleton, hψ_fin_coe]
      exact ψ.injective.eq_iff
    rw [hfib, Finset.sum_singleton, hψ_mult x₀]
  -- Deduce `G_fin.branchValues ⊆ {0, 1, ∞}` and `2 * degree G_fin = degree P.β`.
  have hG_branch :
      G_fin.branchValues ⊆
        {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} := by
    have h1 : G_fin.branchValues ⊆ (G_fin.comp sq).branchValues := by
      rw [FiniteHolomorphicMap.branchValues_comp]
      exact Set.subset_union_right
    have h2 : F_fin.branchValues = P.β.branchValues := by
      change (P.β.comp ψ_fin).branchValues = P.β.branchValues
      rw [FiniteHolomorphicMap.branchValues_comp, hψ_branch, Set.image_empty, Set.empty_union]
    rw [hGsq_eq, h2] at h1
    exact h1.trans P.branchValues_subset
  let Q : AnalyticBelyiPair.{0} :=
    { X := OnePoint ℂ
      β := G_fin
      branchValues_subset := hG_branch }
  refine ⟨Q, Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) (⊤ : ℕ∞), ?_, ?_⟩
  · have hdeg1 : degree (G_fin.comp sq) = degree G_fin * 2 := by
      rw [degree_comp, hsq_coe, degree_onePointMap_pow]
    have hdeg2 : degree F_fin = degree P.β := by
      change degree (P.β.comp ψ_fin) = degree P.β
      rw [degree_comp, hψ_deg, mul_one]
    have hdeg_eq : degree G_fin * 2 = degree P.β := by rw [← hdeg1, hGsq_eq, hdeg2]
    change 2 * degree G_fin = degree P.β
    omega
  · intro z
    rw [Diffeomorph.symm_refl, Diffeomorph.coe_refl, id_eq]
    change P.β (e.symm (g • (z : OnePoint ℂ))) = G_fin ((z ^ 2 : ℂ) : OnePoint ℂ)
    rw [← hF_apply, ← hG_comp, hG_fin_coe, hsq_coe, OnePoint.map_some]

end TauCeti.RiemannSurface
