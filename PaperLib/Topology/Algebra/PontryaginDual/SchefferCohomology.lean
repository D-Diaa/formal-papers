module

public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import PaperLib.Topology.Circle.Bruschlinsky
public import Mathlib.Topology.ContinuousMap.Algebra

import PaperLib.Topology.Algebra.Group.ComfortRoss
import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Circle.AddCircle

/-!
# Scheffer's Homotopy–Homomorphism Decomposition on Compact Connected Abelian Groups

For any compact connected Hausdorff abelian topological group $X$, Scheffer's theorem (1961)
states that every continuous circle-valued map $f \in C(X, \mathbb{T})$ factors uniquely up to
multiplication by a nullhomotopic circle-valued map as $f = \chi \cdot e^{i \theta}$ with a
continuous character $\chi \in \widehat{X}$ and a continuous real phase lift
$\theta \in C(X, \mathbb{R})$ (uniquely normalized by $\theta(1) = 0$ when $f(1) = 1$, and more
generally writing $f(x) = f(1) \cdot \chi(x) \cdot \exp(\theta(x))$ with $\theta(1) = 0$).

From Scheffer's decomposition and Pontryagin biduality we derive:
- Every closed connected subgroup $H \le \mathbb{T}^n$ is isomorphic as a topological group to a
  finite torus $\mathbb{T}^r$.
- The canonical character projection `PontryaginDual.schefferChar` and normalized phase lift
  `PontryaginDual.schefferPhase`, together with their multiplicative laws and functoriality under
  continuous group homomorphisms.
- For any continuous action of a group $G$ by continuous automorphisms of $X$ and any continuous
  $G$-equivariant self-map $\tau : X \to X$, the equivariant factorization
  $\tau(x) = \alpha(x) \cdot \delta(x) \cdot \tau(1)$ into a continuous $G$-equivariant
  endomorphism $\alpha : X \toₜ* X$ and a continuous $G$-equivariant homotopically trivial factor
  $\delta : X \to X$ ($\delta(1) = 1$) lifted by a continuous one-parameter homotopy
  $\delta_t : X \to X$ (`PontryaginDual.exists_schefferEquivariantDecomposition`).

## Main declarations

- `PontryaginDual.closed_connected_subgroup_fin_circle_equiv`: every closed connected subgroup
  of $\mathbb{T}^n$ is isomorphic as a topological group to a finite torus $\mathbb{T}^r$.
- `PontryaginDual.existsUnique_hasPhaseLift_div`, `PontryaginDual.schefferChar`,
  `PontryaginDual.schefferPhase`: Scheffer's unique character-phase decomposition for
  $f \in C(X, \mathbb{T})$ on compact connected Hausdorff abelian groups.
- `PontryaginDual.precompSMul`: left dual action of $G$ on `PontryaginDual X`.
- `PontryaginDual.exists_schefferEquivariantDecomposition`: equivariant endomorphism-perturbation
  factorization $\tau(x) = \alpha(x) \cdot \delta(x) \cdot \tau(1)$ and continuous one-parameter
  subgroup flow $\delta_t$ for continuous $G$-equivariant maps.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped unitInterval

namespace PontryaginDual

section ClosedConnectedSubgroupOfTorus

private lemma continuousMulEquiv_of_iso_discrete_dual {A B : Type*} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
    (e : PontryaginDual B ≃ₜ* PontryaginDual A) : Nonempty (A ≃ₜ* B) :=
  ⟨(compactEvalEquiv A).trans ((congr e.symm).trans (compactEvalEquiv B).symm)⟩

/-- Every closed connected subgroup $H \le (\mathrm{Fin}\,n \to \mathrm{Circle})$ is isomorphic as
a topological group to a finite-dimensional torus `Fin r → Circle`. -/
theorem closed_connected_subgroup_fin_circle_equiv {n : ℕ}
    (H : Subgroup (Fin n → Circle)) (hH : IsClosed (H : Set (Fin n → Circle)))
    [ConnectedSpace H] : ∃ r : ℕ, Nonempty (H ≃ₜ* (Fin r → Circle)) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let gen : (Fin n → ℤ) →+ Additive (PontryaginDual H) :=
    { toFun := fun k ↦ Additive.ofMul
        { toFun := fun z ↦ ∏ i : Fin n, (z.1 i) ^ (k i)
          map_one' := by simp
          map_mul' := fun a b ↦ by
            simp only [Subgroup.coe_mul, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
          continuous_toFun := by
            classical
            have hfin : ∀ s : Finset (Fin n),
                Continuous (fun z : H ↦ ∏ i ∈ s, (z.1 i) ^ (k i)) := fun s ↦ by
              induction s using Finset.induction_on with
              | empty => simpa using continuous_const
              | insert a s ha ih =>
                simp_rw [Finset.prod_insert ha]
                exact ((continuous_zpow (k a)).comp
                  ((continuous_apply a).comp continuous_subtype_val)).mul ih
            exact hfin Finset.univ }
      map_zero' := Additive.toMul.injective (PontryaginDual.ext fun z ↦ by
        change (∏ i : Fin n, (z.1 i) ^ (0 : ℤ)) = 1
        simp)
      map_add' := fun k₁ k₂ ↦ Additive.toMul.injective (PontryaginDual.ext fun z ↦ by
        change (∏ i : Fin n, (z.1 i) ^ (k₁ i + k₂ i)) =
          (∏ i : Fin n, (z.1 i) ^ (k₁ i)) * (∏ i : Fin n, (z.1 i) ^ (k₂ i))
        simp_rw [zpow_add, Finset.prod_mul_distrib]) }
  have hgen_surj : Function.Surjective gen := fun ψ ↦ by
    obtain ⟨k, hk⟩ := TopologicalGroup.exists_monomial_eq_of_isClosed_subgroup_fin_circle H hH
      (Additive.toMul ψ)
    exact ⟨k, Additive.toMul.injective (PontryaginDual.ext fun z ↦ (hk z).symm)⟩
  have hfg : Module.Finite ℤ (Additive (PontryaginDual H)) :=
    Module.Finite.of_surjective gen.toIntLinearMap hgen_surj
  have htf_roots : HasUniqueRoots (PontryaginDual H) := inferInstance
  have htf_mod : Module.IsTorsionFree ℤ (Additive (PontryaginDual H)) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun {c x} hcx ↦ ?_
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have hpow : (Additive.toMul x) ^ c.natAbs = 1 := by
        rcases Int.natAbs_eq c with hc_eq | hc_eq
        · have heq : (c.natAbs : ℤ) • x = 0 := by rwa [← hc_eq]
          simpa [natCast_zsmul] using congrArg Additive.toMul heq
        · have heq : -(c.natAbs : ℤ) • x = 0 := by rwa [← hc_eq]
          rw [neg_smul, neg_eq_zero] at heq
          simpa [natCast_zsmul] using congrArg Additive.toMul heq
      have h1 : (Additive.toMul x) ^ c.natAbs = (1 : PontryaginDual H) ^ c.natAbs := by
        rwa [one_pow]
      exact Additive.toMul.injective
        (htf_roots.pow_left_injective (Int.natAbs_ne_zero.mpr hc) h1)
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ)
    (M := Additive (PontryaginDual H))
  let eLin : (Fin r →₀ ℤ) ≃ₗ[ℤ] Additive (PontryaginDual H) := b.repr.symm
  let _ : TopologicalSpace (Multiplicative (Fin r →₀ ℤ)) := ⊥
  have : DiscreteTopology (Multiplicative (Fin r →₀ ℤ)) := ⟨rfl⟩
  let eDual : Multiplicative (Fin r →₀ ℤ) ≃ₜ* PontryaginDual H :=
    { toFun := fun m ↦ Additive.toMul (eLin (Multiplicative.toAdd m))
      invFun := fun χ ↦ Multiplicative.ofAdd (eLin.symm (Additive.ofMul χ))
      left_inv := fun m ↦ by simp
      right_inv := fun χ ↦ by simp
      map_mul' := fun m₁ m₂ ↦ by
        change Additive.toMul (eLin (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)) = _
        rw [map_add]; rfl
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let eDualTorus : PontryaginDual (Fin r → Circle) ≃ₜ* PontryaginDual H :=
    (finsuppIntEquivPiCircle (Fin r)).symm.trans eDual
  exact ⟨r, continuousMulEquiv_of_iso_discrete_dual eDualTorus⟩

end ClosedConnectedSubgroupOfTorus

section UniversalCoverFinCircle

private lemma hasPhaseLift_div_monomial_of_fin_circle {r : ℕ} (g : C(Fin r → Circle, Circle)) :
    ∃ m : Fin r →₀ ℤ,
      (g * (ContinuousMonoidHom.toContinuousMap (piCircleMonomial m))⁻¹).HasPhaseLift := by
  classical
  let π : C(Fin r → ℝ, Fin r → Circle) :=
    ⟨fun t i ↦ Circle.exp (2 * Real.pi * t i), continuous_pi fun i ↦
      Circle.exp.continuous.comp (continuous_const.mul (continuous_apply i))⟩
  have hgπ_hom : (g.comp π).Homotopic (ContinuousMap.const (Fin r → ℝ) (g (π 0))) :=
    ⟨{ toFun := fun p ↦ g (π (((1 : ℝ) - (p.1 : ℝ)) • p.2))
       continuous_toFun := g.continuous.comp (π.continuous.comp
         (((continuous_const.sub continuous_subtype_val).comp continuous_fst).smul
           continuous_snd))
       map_zero_left := fun t ↦ by simp
       map_one_left := fun _ ↦ by simp }⟩
  have hgπ_lift : (g.comp π).HasPhaseLift :=
    (ContinuousMap.HasPhaseLift.const _).of_homotopic hgπ_hom.symm
  let Θ : C(Fin r → ℝ, ℝ) := hgπ_lift.phaseLift
  have hΘ_exp : ∀ t : Fin r → ℝ, Circle.exp (Θ t) = g (π t) := hgπ_lift.exp_phaseLift
  let ej : Fin r → (Fin r → ℝ) := fun j ↦ Pi.single j 1
  have hπ_shift : ∀ (j : Fin r) (t : Fin r → ℝ), π (t + ej j) = π t := fun j t ↦ funext fun i ↦ by
    dsimp [π, ej]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · simp only [Pi.single_eq_of_ne hij, add_zero]
  have hex_shift : ∀ j : Fin r, ∃ k : ℤ, ∀ t : Fin r → ℝ,
      Θ (t + ej j) = Θ t + 2 * Real.pi * (k : ℝ) := fun j ↦ by
    let Θ₁ : C(Fin r → ℝ, ℝ) := Θ.comp ⟨fun t ↦ t + ej j, continuous_id.add continuous_const⟩
    have h₁ : Circle.exp.comp Θ₁ = g.comp π := ContinuousMap.ext fun t ↦ by
      change Circle.exp (Θ (t + ej j)) = g (π t)
      rw [hΘ_exp, hπ_shift j t]
    exact ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq h₁ hgπ_lift.exp_comp_phaseLift
  choose m hm using hex_shift
  let Ψ : C(Fin r → ℝ, ℝ) :=
    ⟨fun t ↦ Θ t - ∑ j : Fin r, 2 * Real.pi * (m j : ℝ) * t j,
      by fun_prop⟩
  have hΨ_shift : ∀ (j : Fin r) (t : Fin r → ℝ), Ψ (t + ej j) = Ψ t := fun j t ↦ by
    change Θ (t + ej j) - ∑ i : Fin r, 2 * Real.pi * (m i : ℝ) * (t i + ej j i) =
      Θ t - ∑ i : Fin r, 2 * Real.pi * (m i : ℝ) * t i
    rw [hm j t]
    have hsum : (∑ i : Fin r, 2 * Real.pi * (m i : ℝ) * (t i + ej j i)) =
        (∑ i : Fin r, 2 * Real.pi * (m i : ℝ) * t i) + 2 * Real.pi * (m j : ℝ) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hij; simp [ej, Pi.single_eq_of_ne hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hsum]; ring
  have hΨ_zshift_single : ∀ (j : Fin r) (c : ℤ) (t : Fin r → ℝ),
      Ψ (t + (c : ℝ) • ej j) = Ψ t := fun j c ↦ by
    induction c using Int.induction_on with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      have heq : t + ((((k : ℤ) + 1 : ℤ) : ℝ) • ej j) =
          (t + (((k : ℤ) : ℝ) • ej j)) + ej j := by
        ext i; push_cast; simp [add_smul, add_assoc]
      rw [heq, hΨ_shift j, ih]
    | pred k ih =>
      intro t
      have heq : t + (((-(k : ℤ) : ℤ) : ℝ) • ej j) =
          (t + (((-(k : ℤ) - 1 : ℤ) : ℝ) • ej j)) + ej j := by
        ext i; push_cast; simp [sub_smul, add_assoc]
      rw [← ih t, heq, hΨ_shift j]
  have hΨ_int : ∀ (k : Fin r → ℤ) (t : Fin r → ℝ), Ψ (fun i ↦ t i + (k i : ℝ)) = Ψ t := by
    intro k t
    have hsum : ∀ s : Finset (Fin r), ∀ u : Fin r → ℝ,
        Ψ (u + ∑ j ∈ s, (k j : ℝ) • ej j) = Ψ u := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro u; simp
      | insert a s ha ih =>
        intro u
        rw [Finset.sum_insert ha, ← add_assoc, ih, hΨ_zshift_single]
    have hfin : (fun i : Fin r ↦ t i + (k i : ℝ)) = t + ∑ j : Fin r, (k j : ℝ) • ej j := by
      ext i
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ej]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hfin]; exact hsum Finset.univ t
  let pCircle : UnitAddTorus (Fin r) ≃ₜ (Fin r → Circle) :=
    { toEquiv := TauCeti.unitAddTorusEquivPiCircle.toEquiv.trans Additive.toMul
      continuous_toFun := continuous_toMul.comp TauCeti.unitAddTorusEquivPiCircle.continuous
      continuous_invFun := TauCeti.unitAddTorusEquivPiCircle.symm.continuous.comp continuous_ofMul }
  let θ₀ : UnitAddTorus (Fin r) → ℝ := fun u ↦
    Ψ (fun i ↦ (AddCircle.equivIoc (1 : ℝ) 0 (u i)).1)
  have hθ₀_coe : ∀ t : Fin r → ℝ, θ₀ (fun i ↦ (t i : UnitAddCircle)) = Ψ t := fun t ↦ by
    have hex : ∀ i : Fin r, ∃ k : ℤ,
        (AddCircle.equivIoc (1 : ℝ) 0 (t i : UnitAddCircle)).1 = t i + (k : ℝ) := fun i ↦ by
      have hq : ((AddCircle.equivIoc (1 : ℝ) 0 (t i : UnitAddCircle)).1 : UnitAddCircle) =
          (t i : UnitAddCircle) :=
        AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ)) (y := (t i : UnitAddCircle))
      rw [QuotientAddGroup.eq] at hq
      rcases hq with ⟨k, hk⟩
      have hkt : (k : ℝ) = - (AddCircle.equivIoc (1 : ℝ) 0 (t i : UnitAddCircle)).1 + t i := by
        simpa using hk
      exact ⟨-k, by push_cast; linarith⟩
    choose k hk using hex
    change Ψ (fun i ↦ (AddCircle.equivIoc (1 : ℝ) 0 (t i : UnitAddCircle)).1) = Ψ t
    simp_rw [hk]; exact hΨ_int k t
  have hθ₀_cont : Continuous θ₀ := by
    refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
    choose t₀ ht₀ using fun i ↦ QuotientAddGroup.mk_surjective (u₀ i)
    let L : ∀ i : Fin r, OpenPartialHomeomorph ℝ UnitAddCircle :=
      fun i ↦ AddCircle.openPartialHomeomorphCoe (1 : ℝ) (t₀ i - 1 / 2)
    let U : Set (UnitAddTorus (Fin r)) := Set.univ.pi fun i ↦ (L i).target
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦ (L i).open_target
    have ht₀_src : ∀ i : Fin r, t₀ i ∈ (L i).source := fun i ↦ by
      simp only [L, AddCircle.openPartialHomeomorphCoe_source, mem_Ioo]
      constructor <;> linarith
    have hu₀_U : u₀ ∈ U := fun i _ ↦ by
      rw [← ht₀ i, show (t₀ i : UnitAddCircle) = L i (t₀ i) from rfl]
      exact (L i).map_source (ht₀_src i)
    let s : UnitAddTorus (Fin r) → ℝ := fun u ↦ Ψ (fun i ↦ (L i).symm (u i))
    have hcoord : ContinuousAt (fun (u : UnitAddTorus (Fin r)) (i : Fin r) ↦ (L i).symm (u i))
        u₀ :=
      continuousAt_pi.mpr fun i ↦ by
        have hL : ContinuousAt (L i).symm (u₀ i) :=
          (L i).continuousOn_symm.continuousAt ((L i).open_target.mem_nhds (hu₀_U i trivial))
        have hi : ContinuousAt (fun u : UnitAddTorus (Fin r) ↦ u i) u₀ :=
          (continuous_apply i).continuousAt (x := u₀)
        exact ContinuousAt.comp hL hi
    have hs_cont : ContinuousAt s u₀ := Ψ.continuous.continuousAt.comp hcoord
    refine hs_cont.congr ?_
    filter_upwards [hU_open.mem_nhds hu₀_U] with u hu
    have hu_eq : u = fun i ↦ (((L i).symm (u i) : ℝ) : UnitAddCircle) := funext fun i ↦
      ((L i).right_inv (hu i trivial)).symm
    conv_rhs => rw [hu_eq, hθ₀_coe]
  let θ : C(Fin r → Circle, ℝ) := ⟨θ₀ ∘ pCircle.symm, hθ₀_cont.comp pCircle.symm.continuous⟩
  let mFinsupp : Fin r →₀ ℤ := Finsupp.equivFunOnFinite.symm m
  refine ⟨mFinsupp, ContinuousMap.hasPhaseLift_iff.mpr ⟨θ, fun z ↦ ?_⟩⟩
  let u : UnitAddTorus (Fin r) := pCircle.symm z
  let t : Fin r → ℝ := fun i ↦ (AddCircle.equivIoc (1 : ℝ) 0 (u i)).1
  have hu_eq : u = fun i ↦ (t i : UnitAddCircle) := funext fun i ↦
    (AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (0 : ℝ)) (y := u i)).symm
  have hz_eq : z = π t := by
    have hp : pCircle u = z := pCircle.apply_symm_apply z
    rw [← hp, hu_eq]
    ext1 i
    change (TauCeti.unitAddTorusEquivPiCircle (fun j ↦ (t j : UnitAddCircle))).toMul i =
      Circle.exp (2 * Real.pi * t i)
    rw [TauCeti.toMul_unitAddTorusEquivPiCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  have hθz : θ z = Ψ t := rfl
  have hmono_z : (piCircleMonomial mFinsupp) (π t) =
      Circle.exp (∑ i : Fin r, 2 * Real.pi * (m i : ℝ) * t i) := by
    rw [piCircleMonomial_apply, Finsupp.prod_of_support_subset mFinsupp (Finset.subset_univ _) _
      (fun _ _ ↦ zpow_zero _)]
    have hexp_sum : Circle.exp (∑ i : Fin r, 2 * Real.pi * (m i : ℝ) * t i) =
        ∏ i : Fin r, Circle.exp (2 * Real.pi * (m i : ℝ) * t i) := by
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Circle.exp_add, Finset.prod_insert ha, ih]
    rw [hexp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (Circle.exp (2 * Real.pi * t i)) ^ m i = Circle.exp (2 * Real.pi * (m i : ℝ) * t i)
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    congr 1; ring
  rw [hθz]
  change Circle.exp (Θ t - ∑ i : Fin r, 2 * Real.pi * (m i : ℝ) * t i) =
    g z * ((piCircleMonomial mFinsupp) z)⁻¹
  rw [Circle.exp_sub, hΘ_exp, hz_eq, hmono_z, div_eq_mul_inv]

end UniversalCoverFinCircle

section SchefferTheorem

private lemma eq_one_of_continuousMonoidHom_hasPhaseLift {X : Type*} [CommGroup X]
    [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [ConnectedSpace X]
    {χ : PontryaginDual X} (h : (ContinuousMonoidHom.toContinuousMap χ).HasPhaseLift) :
    χ = 1 := by
  obtain ⟨θ, hθ⟩ := h
  have hexp_diff : ∀ p : X × X,
      Circle.exp (θ (p.1 * p.2) - (θ p.1 + θ p.2)) = 1 := fun ⟨x, y⟩ ↦ by
    rw [Circle.exp_sub, Circle.exp_add]
    have h1 : Circle.exp (θ (x * y)) = χ (x * y) := congrArg (fun f : C(X, Circle) ↦ f (x * y)) hθ
    have h2 : Circle.exp (θ x) = χ x := congrArg (fun f : C(X, Circle) ↦ f x) hθ
    have h3 : Circle.exp (θ y) = χ y := congrArg (fun f : C(X, Circle) ↦ f y) hθ
    rw [h1, h2, h3, _root_.map_mul, div_self']
  let diffMap : X × X → ℝ := fun p ↦ θ (p.1 * p.2) - (θ p.1 + θ p.2)
  have hdiff_cont : Continuous diffMap :=
    (θ.continuous.comp continuous_mul).sub
      ((θ.continuous.comp continuous_fst).add (θ.continuous.comp continuous_snd))
  have hdiff_const : ∀ x y : X, θ (x * y) - (θ x + θ y) = θ 1 - (θ 1 + θ 1) := fun x y ↦ by
    let Z : Set ℝ := Set.range fun k : ℤ ↦ 2 * Real.pi * (k : ℝ)
    have hZ_sub : ∀ p : X × X, diffMap p ∈ Z := fun p ↦ by
      have hexp := hexp_diff p
      rw [Circle.exp_eq_one] at hexp
      rcases hexp with ⟨k, hk⟩
      exact ⟨k, by dsimp [Z, diffMap]; rw [hk, mul_comm]⟩
    have hdiscr : DiscreteTopology Z :=
      discreteTopology_iff_isOpen_singleton.mpr fun ⟨r, k, hk⟩ ↦ by
        let V : Set ℝ := Set.Ioo (r - Real.pi) (r + Real.pi)
        have hV : ((Subtype.val : Z → ℝ) ⁻¹' V) = {⟨r, k, hk⟩} := by
          ext ⟨s, m, hm⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, V, Set.mem_Ioo]
          refine ⟨fun hlt ↦ ?_, fun heq ↦ by rw [heq]; constructor <;> linarith [Real.pi_pos]⟩
          have heq_pi : (m : ℝ) - (k : ℝ) = (s - r) / (2 * Real.pi) := by
            rw [← hm, ← hk]; field_simp [Real.two_pi_pos.ne']
          have hlt1 : |(s - r) / (2 * Real.pi)| < 1 := by
            rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_one Real.two_pi_pos, abs_lt]
            constructor <;> linarith
          have hm_k : |(m - k : ℤ)| < 1 := by
            rw [← heq_pi] at hlt1
            exact_mod_cast hlt1
          rcases abs_lt.mp hm_k with ⟨hm1, hm2⟩
          have hmk0 : m = k := by omega
          rw [← hm, ← hk, hmk0]
        rw [← hV]
        exact isOpen_Ioo.preimage continuous_subtype_val
    let gZ : X × X → Z := fun p ↦ ⟨diffMap p, hZ_sub p⟩
    have hgZ_cont : Continuous gZ := hdiff_cont.subtype_mk _
    have hpre_clopen : ∀ z : Z, IsClopen (gZ ⁻¹' {z}) := fun z ↦
      ⟨(isClosed_singleton.preimage hgZ_cont), (isOpen_discrete {z}).preimage hgZ_cont⟩
    have huniv : gZ ⁻¹' {gZ (1, 1)} = Set.univ :=
      (isClopen_iff.mp (hpre_clopen (gZ (1, 1)))).resolve_left <| by
        intro hemp
        have hmem : (1, 1) ∈ gZ ⁻¹' {gZ (1, 1)} := rfl
        rw [hemp] at hmem
        exact hmem
    have hxy := huniv ▸ Set.mem_univ (x, y)
    simpa [diffMap, gZ] using
      congrArg Subtype.val (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hxy))
  let φ : X → ℝ := fun x ↦ θ x - θ 1
  have hφ_add : ∀ x y : X, φ (x * y) = φ x + φ y := fun x y ↦ by
    have := hdiff_const x y
    dsimp [φ]
    linarith
  have hφ_cont : Continuous φ := θ.continuous.sub continuous_const
  have hφ_bdd : ∃ C : ℝ, ∀ x : X, |φ x| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range hφ_cont).isBounded.subset_closedBall 0
    exact ⟨C, fun x ↦ by simpa [Real.dist_eq] using hC ⟨x, rfl⟩⟩
  obtain ⟨C, hC⟩ := hφ_bdd
  have hφ_zero : ∀ x : X, φ x = 0 := fun x ↦ by
    by_contra hne
    have hpos : 0 < |φ x| := abs_pos.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_gt (C / |φ x|)
    have hpow_eq : ∀ n : ℕ, φ (x ^ n) = (n : ℝ) * φ x := fun n ↦ by
      induction n with
      | zero => simp [φ]
      | succ n ih => rw [pow_succ, hφ_add, ih]; push_cast; ring
    have hle : (N : ℝ) * |φ x| ≤ C := by
      have := hC (x ^ N)
      rwa [hpow_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at this
    have hlt : C < (N : ℝ) * |φ x| := (div_lt_iff₀ hpos).mp hN
    linarith
  refine PontryaginDual.ext fun x ↦ ?_
  have hexp1 : Circle.exp (θ 1) = 1 := by
    have := congrArg (fun f : C(X, Circle) ↦ f 1) hθ
    simpa using this
  have hθx : Circle.exp (θ x) = Circle.exp (φ x + θ 1) := by simp [φ]
  have hcx : χ x = Circle.exp (θ x) := (congrArg (fun f : C(X, Circle) ↦ f x) hθ).symm
  rw [hcx, hθx, hφ_zero x, zero_add, hexp1]; rfl

private lemma exists_hasPhaseLift_div_of_connected {X : Type*} [CommGroup X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X] [ConnectedSpace X] (f : C(X, Circle)) :
    ∃ χ : PontryaginDual X,
      (f * (ContinuousMonoidHom.toContinuousMap χ)⁻¹).HasPhaseLift := by
  classical
  let fℂ : C(X, ℂ) := ⟨fun x ↦ (f x : ℂ), continuous_subtype_val.comp f.continuous⟩
  have hmem : fℂ ∈ closure
      ((Submodule.span ℂ (Set.range (toContinuousMap (G := X))) : Submodule ℂ C(X, ℂ)) :
        Set C(X, ℂ)) :=
    dense_span_toContinuousMap fℂ
  obtain ⟨P, hP_span, hP_dist⟩ := Metric.mem_closure_iff.mp hmem (1 / 2) (by norm_num)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_span
  let n : ℕ := c.support.card
  let e : Fin n ≃ c.support := c.support.equivFin.symm
  let α : X →ₜ* (Fin n → Circle) :=
    { toFun := fun x i ↦ (e i).1 x
      map_one' := funext fun i ↦ _root_.map_one (e i).1
      map_mul' := fun x y ↦ funext fun i ↦ _root_.map_mul (e i).1 x y
      continuous_toFun := continuous_pi fun i ↦ (e i).1.continuous }
  let H : Subgroup (Fin n → Circle) := α.toMonoidHom.range
  have hH_closed : IsClosed (H : Set (Fin n → Circle)) := (isCompact_range α.continuous).isClosed
  let αH : X →ₜ* H :=
    { toFun := fun x ↦ ⟨α x, x, rfl⟩
      map_one' := Subtype.ext α.map_one
      map_mul' := fun x y ↦ Subtype.ext (α.map_mul x y)
      continuous_toFun := α.continuous.subtype_mk _ }
  have hαH_surj : Function.Surjective αH := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have : ConnectedSpace H := hαH_surj.connectedSpace αH.continuous
  obtain ⟨r, ⟨eT⟩⟩ := closed_connected_subgroup_fin_circle_equiv H hH_closed
  have hQ_cont : Continuous (fun z : H ↦ ∑ i : Fin n, c (e i).1 * (z.1 i : ℂ)) := by
    suffices ∀ s : Finset (Fin n), Continuous fun z : H ↦ ∑ i ∈ s, c (e i).1 * (z.1 i : ℂ) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul
        (continuous_subtype_val.comp ((continuous_apply a).comp continuous_subtype_val))).add ih
  let Q : C(H, ℂ) := ⟨fun z ↦ ∑ i : Fin n, c (e i).1 * (z.1 i : ℂ), hQ_cont⟩
  have hQ_α : ∀ x : X, Q (αH x) = P x := fun x ↦ by
    change (∑ i : Fin n, c (e i).1 * ((e i).1 x : ℂ)) = P x
    rw [← hc]
    simp only [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, toContinuousMap_apply]
    refine Finset.sum_bij (fun i _ ↦ (e i).1) (fun i _ ↦ (e i).2)
      (fun i₁ i₂ _ _ h ↦ e.injective (Subtype.ext h))
      (fun χ hχ ↦ ⟨e.symm ⟨χ, hχ⟩, Finset.mem_univ _, congrArg Subtype.val
        (e.apply_symm_apply ⟨χ, hχ⟩)⟩)
      fun i _ ↦ rfl
  have hP_norm_dist : ∀ x : X, ‖(f x : ℂ) - P x‖ < 1 / 2 := fun x ↦ by
    have h1 : dist (fℂ x) (P x) ≤ dist fℂ P := ContinuousMap.dist_apply_le_dist x
    simp_rw [dist_eq_norm] at h1 hP_dist
    exact h1.trans_lt hP_dist
  have hQ_ne : ∀ z : H, Q z ≠ 0 := fun z hz ↦ by
    obtain ⟨x, rfl⟩ := hαH_surj z
    have hnorm : ‖(f x : ℂ)‖ = 1 := Circle.norm_coe (f x)
    have hsub := hP_norm_dist x
    rw [← hQ_α x, hz, sub_zero, hnorm] at hsub
    norm_num at hsub
  let g : C(H, Circle) :=
    ⟨fun z ↦ ⟨Q z / ‖Q z‖, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (hQ_ne z))]⟩,
      (Q.continuous.div (Complex.continuous_ofReal.comp Q.continuous.norm)
        fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hQ_ne z))).subtype_mk _⟩
  have hnorm_lt : ∀ x : X, ‖(f x : ℂ) - ((g.comp αH.toContinuousMap) x : ℂ)‖ < 2 := fun x ↦ by
    have hsub : ‖(f x : ℂ) - P x‖ < 1 / 2 := hP_norm_dist x
    have hPx : P x ≠ 0 := by rw [← hQ_α x]; exact hQ_ne (αH x)
    have hrad : ‖P x - Q (αH x) / ‖Q (αH x)‖‖ = |‖P x‖ - 1| := by
      rw [hQ_α x]
      have hpos : 0 < ‖P x‖ := norm_pos_iff.mpr hPx
      have heq : P x - P x / (‖P x‖ : ℂ) = (((1 : ℝ) - (‖P x‖)⁻¹ : ℝ) : ℂ) * P x := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, div_eq_inv_mul]
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      conv_lhs => rhs; rw [← abs_of_pos hpos]
      rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ hpos.ne', abs_sub_comm]
    have htri : |‖P x‖ - 1| ≤ ‖P x - (f x : ℂ)‖ := by
      have h1 := abs_norm_sub_norm_le (P x) (f x : ℂ)
      rwa [Circle.norm_coe] at h1
    have hclose : ‖P x - ((g.comp αH.toContinuousMap) x : ℂ)‖ < 1 / 2 := by
      change ‖P x - Q (αH x) / ‖Q (αH x)‖‖ < 1 / 2
      rw [hrad]
      exact htri.trans_lt (by rwa [norm_sub_rev])
    calc ‖(f x : ℂ) - ((g.comp αH.toContinuousMap) x : ℂ)‖
        = ‖((f x : ℂ) - P x) + (P x - ((g.comp αH.toContinuousMap) x : ℂ))‖ := by ring_nf
      _ ≤ ‖(f x : ℂ) - P x‖ + ‖P x - ((g.comp αH.toContinuousMap) x : ℂ)‖ := norm_add_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hsub hclose
      _ < 2 := by norm_num
  have hhom : f.Homotopic (g.comp αH.toContinuousMap) :=
    ContinuousMap.homotopic_of_norm_sub_lt hnorm_lt
  obtain ⟨m, hm⟩ :=
    hasPhaseLift_div_monomial_of_fin_circle
      (g.comp (eT.symm : (Fin r → Circle) →ₜ* H).toContinuousMap)
  let ψ : PontryaginDual H := (piCircleMonomial m).comp (eT : H →ₜ* (Fin r → Circle))
  let χ : PontryaginDual X := ψ.comp αH
  have hψ_comp : g * (ContinuousMonoidHom.toContinuousMap ψ)⁻¹ =
      ((g.comp (eT.symm : (Fin r → Circle) →ₜ* H).toContinuousMap) *
        (ContinuousMonoidHom.toContinuousMap (piCircleMonomial m))⁻¹).comp
          (eT : H →ₜ* (Fin r → Circle)).toContinuousMap := by
    ext1 z
    change g z * (piCircleMonomial m (eT z))⁻¹ =
      g (eT.symm (eT z)) * (piCircleMonomial m (eT z))⁻¹
    rw [eT.symm_apply_apply]
  have hgψ_lift : (g * (ContinuousMonoidHom.toContinuousMap ψ)⁻¹).HasPhaseLift := by
    rw [hψ_comp]; exact hm.comp _
  have hgα_lift : ((g.comp αH.toContinuousMap) *
      (ContinuousMonoidHom.toContinuousMap χ)⁻¹).HasPhaseLift := by
    have heq : (g.comp αH.toContinuousMap) * (ContinuousMonoidHom.toContinuousMap χ)⁻¹ =
        (g * (ContinuousMonoidHom.toContinuousMap ψ)⁻¹).comp αH.toContinuousMap := by
      ext1 x; rfl
    rw [heq]; exact hgψ_lift.comp _
  refine ⟨χ, hgα_lift.of_homotopic ?_⟩
  exact hhom.symm.mul (ContinuousMap.Homotopic.refl _)

/-- **Scheffer's Theorem** (1961): on a compact connected Hausdorff abelian topological group $X$,
every continuous circle-valued map $f \in C(X, \mathbb{T})$ admits a unique continuous character
$\chi \in \widehat{X}$ such that $f \cdot \chi^{-1}$ admits a continuous real phase lift along
`Circle.exp` (equivalently, $f$ is freely homotopic to $\chi$). -/
theorem existsUnique_hasPhaseLift_div {X : Type*} [CommGroup X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X] [ConnectedSpace X] (f : C(X, Circle)) :
    ∃! χ : PontryaginDual X,
      (f * (ContinuousMonoidHom.toContinuousMap χ)⁻¹).HasPhaseLift := by
  obtain ⟨χ, hχ⟩ := exists_hasPhaseLift_div_of_connected f
  refine ⟨χ, hχ, fun χ' hχ' ↦ ?_⟩
  have hdiv : (ContinuousMonoidHom.toContinuousMap (χ' * χ⁻¹)).HasPhaseLift := by
    have heq : ContinuousMonoidHom.toContinuousMap (χ' * χ⁻¹) =
        (f * (ContinuousMonoidHom.toContinuousMap χ)⁻¹) *
          (f * (ContinuousMonoidHom.toContinuousMap χ')⁻¹)⁻¹ := by
      ext1 x
      change χ' x * (χ x)⁻¹ = (f x * (χ x)⁻¹) * (f x * (χ' x)⁻¹)⁻¹
      rw [mul_inv_rev, inv_inv]
      calc χ' x * (χ x)⁻¹
          = (f x * (f x)⁻¹) * (χ' x * (χ x)⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = (f x * (χ x)⁻¹) * (χ' x * (f x)⁻¹) := by ac_rfl
    rw [heq]; exact hχ.mul hχ'.inv
  exact mul_inv_eq_one.mp (eq_one_of_continuousMonoidHom_hasPhaseLift hdiv)

variable {X : Type*} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X]

/-- The unique continuous character $\chi \in \widehat{X}$ associated to $f \in C(X, \mathbb{T})$
by Scheffer's theorem (`PontryaginDual.existsUnique_hasPhaseLift_div`). -/
def schefferChar (f : C(X, Circle)) : PontryaginDual X :=
  (existsUnique_hasPhaseLift_div f).choose

/-- Characterization of `PontryaginDual.schefferChar f`: `(f * χ⁻¹).HasPhaseLift` holds iff
`χ = schefferChar f`. -/
theorem schefferChar_spec (f : C(X, Circle)) :
    (f * (ContinuousMonoidHom.toContinuousMap (schefferChar f))⁻¹).HasPhaseLift :=
  (existsUnique_hasPhaseLift_div f).choose_spec.1

/-- Uniqueness of `PontryaginDual.schefferChar f`. -/
theorem schefferChar_eq_of_hasPhaseLift_div {f : C(X, Circle)} {χ : PontryaginDual X}
    (h : (f * (ContinuousMonoidHom.toContinuousMap χ)⁻¹).HasPhaseLift) :
    χ = schefferChar f :=
  (existsUnique_hasPhaseLift_div f).choose_spec.2 χ h

/-- Pointwise existence of the normalized Scheffer phase lift on a compact connected Hausdorff
abelian group. -/
theorem existsUnique_schefferPhase (f : C(X, Circle)) :
    ∃! θ : C(X, ℝ), θ 1 = 0 ∧
      ∀ x : X, f x = f 1 * schefferChar f x * Circle.exp (θ x) := by
  have hlift := schefferChar_spec f
  let θ₀ := hlift.phaseLift
  let θ : C(X, ℝ) := θ₀ - ContinuousMap.const X (θ₀ 1)
  have h1 : Circle.exp (θ₀ 1) = f 1 := by
    have h := hlift.exp_phaseLift 1
    change Circle.exp (θ₀ 1) = f 1 * (schefferChar f 1)⁻¹ at h
    rwa [_root_.map_one (schefferChar f), inv_one, mul_one] at h
  have hx : ∀ x : X, Circle.exp (θ₀ x) = f x * (schefferChar f x)⁻¹ := fun x ↦
    hlift.exp_phaseLift x
  have hθ1 : θ 1 = 0 := by simp [θ]
  have hθx : ∀ x : X, f x = f 1 * schefferChar f x * Circle.exp (θ x) := fun x ↦ by
    have hs : Circle.exp (θ₀ x - θ₀ 1) = (f x * (schefferChar f x)⁻¹) * (f 1)⁻¹ := by
      rw [Circle.exp_sub, hx x, h1, div_eq_mul_inv]
    change f x = f 1 * schefferChar f x * Circle.exp (θ₀ x - θ₀ 1)
    rw [hs]
    simp [mul_assoc, mul_left_comm, mul_comm]
  refine ⟨θ, ⟨hθ1, hθx⟩, fun θ' ⟨hθ'1, hθ'⟩ ↦ ?_⟩
  have hdiff : Circle.exp.comp (θ' - θ) = 1 := ContinuousMap.ext fun x ↦ by
    have hce : Circle.exp (θ' x) = Circle.exp (θ x) :=
      mul_left_cancel (a := f 1 * schefferChar f x) ((hθ' x).symm.trans (hθx x))
    simp [Circle.exp_sub, hce]
  have hconst1 : Circle.exp.comp (0 : C(X, ℝ)) = 1 := by ext x; simp
  obtain ⟨m, hm⟩ := ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq hdiff hconst1
  have hm1 := hm 1
  simp only [ContinuousMap.sub_apply, ContinuousMap.zero_apply, zero_add,
    hθ'1, hθ1, sub_zero] at hm1
  have hm0 : m = 0 := by
    have h0 : (2 * Real.pi) * (m : ℝ) = 0 := by linarith
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left Real.two_pi_pos.ne')
  ext x
  have hmx := hm x
  rw [hm0, Int.cast_zero, mul_zero] at hmx
  simp only [ContinuousMap.sub_apply, ContinuousMap.zero_apply, zero_add] at hmx
  linarith

/-- The unique continuous real phase lift `θ : C(X, ℝ)` normalized by `θ 1 = 0` such that
`f x = f 1 * schefferChar f x * Circle.exp (θ x)` for all `x : X`. -/
def schefferPhase (f : C(X, Circle)) : C(X, ℝ) :=
  (existsUnique_schefferPhase f).choose

@[simp]
theorem schefferPhase_one (f : C(X, Circle)) : schefferPhase f 1 = 0 :=
  (existsUnique_schefferPhase f).choose_spec.1.1

/-- Canonical factorization `f x = f 1 * schefferChar f x * Circle.exp (schefferPhase f x)`
for `f : C(X, Circle)`. -/
theorem eq_mul_schefferChar_mul_exp_schefferPhase (f : C(X, Circle)) (x : X) :
    f x = f 1 * schefferChar f x * Circle.exp (schefferPhase f x) :=
  (existsUnique_schefferPhase f).choose_spec.1.2 x

/-- Uniqueness of the normalized continuous real phase lift `PontryaginDual.schefferPhase f`. -/
theorem schefferPhase_eq_of_eq {f : C(X, Circle)} {θ : C(X, ℝ)} (h1 : θ 1 = 0)
    (heq : ∀ x : X, f x = f 1 * schefferChar f x * Circle.exp (θ x)) :
    θ = schefferPhase f :=
  (existsUnique_schefferPhase f).choose_spec.2 θ ⟨h1, heq⟩

@[simp]
theorem schefferChar_one : schefferChar (1 : C(X, Circle)) = 1 := by
  refine (schefferChar_eq_of_hasPhaseLift_div ?_).symm
  have heq : (1 : C(X, Circle)) *
      (ContinuousMonoidHom.toContinuousMap (1 : PontryaginDual X))⁻¹ = 1 := by
    ext1 x; change (1 : Circle) * (1 : Circle)⁻¹ = 1; simp
  rw [heq]; exact ContinuousMap.HasPhaseLift.one

@[simp]
theorem schefferChar_const (c : Circle) : schefferChar (ContinuousMap.const X c) = 1 := by
  refine (schefferChar_eq_of_hasPhaseLift_div ?_).symm
  have heq : ContinuousMap.const X c *
      (ContinuousMonoidHom.toContinuousMap (1 : PontryaginDual X))⁻¹ =
      ContinuousMap.const X c := by
    ext1 x; change c * (1 : Circle)⁻¹ = c; simp
  rw [heq]; exact ContinuousMap.HasPhaseLift.const c

@[simp]
theorem schefferChar_mul (f g : C(X, Circle)) :
    schefferChar (f * g) = schefferChar f * schefferChar g := by
  refine (schefferChar_eq_of_hasPhaseLift_div ?_).symm
  have heq : (f * g) * (ContinuousMonoidHom.toContinuousMap (schefferChar f * schefferChar g))⁻¹ =
      (f * (ContinuousMonoidHom.toContinuousMap (schefferChar f))⁻¹) *
        (g * (ContinuousMonoidHom.toContinuousMap (schefferChar g))⁻¹) := by
    ext1 x
    change f x * g x * (schefferChar f x * schefferChar g x)⁻¹ =
      (f x * (schefferChar f x)⁻¹) * (g x * (schefferChar g x)⁻¹)
    simp [mul_assoc, mul_left_comm, mul_comm]
  rw [heq]
  exact (schefferChar_spec f).mul (schefferChar_spec g)

@[simp]
theorem schefferChar_inv (f : C(X, Circle)) :
    schefferChar f⁻¹ = (schefferChar f)⁻¹ := by
  refine (schefferChar_eq_of_hasPhaseLift_div ?_).symm
  convert (schefferChar_spec f).inv using 1
  ext1 x
  change (f x)⁻¹ * ((schefferChar f x)⁻¹)⁻¹ = (f x * (schefferChar f x)⁻¹)⁻¹
  simp [mul_comm]

@[simp]
theorem schefferChar_continuousMonoidHom (χ : PontryaginDual X) :
    schefferChar (ContinuousMonoidHom.toContinuousMap χ) = χ := by
  refine (schefferChar_eq_of_hasPhaseLift_div ?_).symm
  have heq : ContinuousMonoidHom.toContinuousMap χ * (ContinuousMonoidHom.toContinuousMap χ)⁻¹ =
      (1 : C(X, Circle)) := by
    ext1 x; change χ x * (χ x)⁻¹ = 1; exact mul_inv_cancel (χ x)
  rw [heq]; exact ContinuousMap.HasPhaseLift.one

/-- Naturality of `PontryaginDual.schefferChar` under continuous group homomorphisms. -/
theorem schefferChar_comp_continuousMonoidHom {Y : Type*} [CommGroup Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (f : C(X, Circle)) (φ : Y →ₜ* X) :
    schefferChar (f.comp φ.toContinuousMap) = (schefferChar f).comp φ := by
  refine (schefferChar_eq_of_hasPhaseLift_div ?_).symm
  have heq : f.comp φ.toContinuousMap *
      (ContinuousMonoidHom.toContinuousMap ((schefferChar f).comp φ))⁻¹ =
      (f * (ContinuousMonoidHom.toContinuousMap (schefferChar f))⁻¹).comp φ.toContinuousMap := by
    ext1 y; rfl
  rw [heq]
  exact (schefferChar_spec f).comp _

@[simp]
theorem schefferPhase_zero_of_one : schefferPhase (1 : C(X, Circle)) = 0 := by
  symm
  exact schefferPhase_eq_of_eq rfl fun x ↦ by simp

@[simp]
theorem schefferPhase_const (c : Circle) : schefferPhase (ContinuousMap.const X c) = 0 := by
  symm
  exact schefferPhase_eq_of_eq rfl fun x ↦ by simp

@[simp]
theorem schefferPhase_mul (f g : C(X, Circle)) :
    schefferPhase (f * g) = schefferPhase f + schefferPhase g := by
  symm
  refine schefferPhase_eq_of_eq (by simp) fun x ↦ ?_
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, schefferChar_mul, mul_apply,
    ContinuousMap.add_apply, Circle.exp_add]
  have hf := eq_mul_schefferChar_mul_exp_schefferPhase f x
  have hg := eq_mul_schefferChar_mul_exp_schefferPhase g x
  rw [hf, hg]
  simp [mul_assoc, mul_left_comm, mul_comm]

@[simp]
theorem schefferPhase_inv (f : C(X, Circle)) :
    schefferPhase f⁻¹ = -schefferPhase f := by
  symm
  refine schefferPhase_eq_of_eq (by simp) fun x ↦ ?_
  rw [ContinuousMap.inv_apply, ContinuousMap.inv_apply, schefferChar_inv, inv_apply,
    ContinuousMap.neg_apply, Circle.exp_neg]
  conv_lhs => rw [eq_mul_schefferChar_mul_exp_schefferPhase f x]
  simp [mul_assoc, mul_comm]

/-- Naturality of `PontryaginDual.schefferPhase` under continuous group homomorphisms. -/
theorem schefferPhase_comp_continuousMonoidHom {Y : Type*} [CommGroup Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (f : C(X, Circle)) (φ : Y →ₜ* X) :
    schefferPhase (f.comp φ.toContinuousMap) = (schefferPhase f).comp φ.toContinuousMap := by
  symm
  refine schefferPhase_eq_of_eq (by simp) fun y ↦ ?_
  have heq := eq_mul_schefferChar_mul_exp_schefferPhase f (φ y)
  change f (φ y) = f (φ 1) * (schefferChar (f.comp φ.toContinuousMap)) y *
    Circle.exp ((schefferPhase f) (φ y))
  rwa [_root_.map_one, schefferChar_comp_continuousMonoidHom]

end SchefferTheorem

section EquivariantDecompositionAndFlow

variable {G X : Type*} [Group G] [CommGroup X] [TopologicalSpace X]
  [MulDistribMulAction G X] [ContinuousConstSMul G X]

/-- Precomposition action of $g \in G$ on `PontryaginDual X` defined by
`(precompSMul g χ) x = χ (g⁻¹ • x)`. -/
def precompSMul (g : G) (χ : PontryaginDual X) : PontryaginDual X where
  toFun x := χ (g⁻¹ • x)
  map_one' := by rw [smul_one, _root_.map_one]
  map_mul' x y := by rw [smul_mul', _root_.map_mul]
  continuous_toFun := χ.continuous.comp (continuous_const_smul g⁻¹)

@[simp, grind =]
theorem precompSMul_apply (g : G) (χ : PontryaginDual X) (x : X) :
    precompSMul g χ x = χ (g⁻¹ • x) := by rfl

@[simp]
theorem precompSMul_one (χ : PontryaginDual X) : precompSMul (1 : G) χ = χ :=
  PontryaginDual.ext fun x ↦ by simp

@[simp]
theorem precompSMul_mul_group (g h : G) (χ : PontryaginDual X) :
    precompSMul (g * h) χ = precompSMul g (precompSMul h χ) :=
  PontryaginDual.ext fun x ↦ by simp [mul_inv_rev, mul_smul]

@[simp]
theorem precompSMul_map_one (g : G) : precompSMul g (1 : PontryaginDual X) = 1 :=
  PontryaginDual.ext fun _ ↦ rfl

@[simp]
theorem precompSMul_map_mul (g : G) (χ₁ χ₂ : PontryaginDual X) :
    precompSMul g (χ₁ * χ₂) = precompSMul g χ₁ * precompSMul g χ₂ :=
  PontryaginDual.ext fun _ ↦ rfl

/-- Left multiplication by `g : G` on `X` packaged as a continuous group automorphism
`X →ₜ* X`. -/
def smulContinuousEnd (g : G) : X →ₜ* X where
  toFun x := g • x
  map_one' := smul_one g
  map_mul' := smul_mul' g
  continuous_toFun := continuous_const_smul g

@[simp, grind =]
theorem smulContinuousEnd_apply (g : G) (x : X) : smulContinuousEnd g x = g • x := by rfl

/-- Left `precompSMul g` as a continuous group automorphism of `PontryaginDual X`. -/
def precompSMulHom (g : G) : PontryaginDual X →ₜ* PontryaginDual X where
  toFun := precompSMul g
  map_one' := precompSMul_map_one g
  map_mul' := precompSMul_map_mul g
  continuous_toFun := (PontryaginDual.map (smulContinuousEnd g⁻¹)).continuous

@[simp, grind =]
theorem precompSMulHom_apply (g : G) (χ : PontryaginDual X) :
    precompSMulHom g χ = precompSMul g χ := by rfl

section CompactConnectedFlow

variable [IsTopologicalGroup X] [CompactSpace X] [T2Space X] [ConnectedSpace X]

private def dualEndOfContinuousMap {τ : X → X} (hcont : Continuous τ) :
    PontryaginDual X →ₜ* PontryaginDual X where
  toFun χ := schefferChar ⟨fun x ↦ χ (τ x), χ.continuous.comp hcont⟩
  map_one' := by
    have h1 : (⟨fun x ↦ (1 : PontryaginDual X) (τ x),
        (1 : PontryaginDual X).continuous.comp hcont⟩ : C(X, Circle)) = 1 := by
      ext1 x; rfl
    change schefferChar _ = 1
    rw [h1, schefferChar_one]
  map_mul' χ₁ χ₂ := by
    have hm : (⟨fun x ↦ (χ₁ * χ₂) (τ x), (χ₁ * χ₂).continuous.comp hcont⟩ : C(X, Circle)) =
        ⟨fun x ↦ χ₁ (τ x), χ₁.continuous.comp hcont⟩ *
          ⟨fun x ↦ χ₂ (τ x), χ₂.continuous.comp hcont⟩ := by
      ext1 x; rfl
    change schefferChar _ = _
    rw [hm, schefferChar_mul]
  continuous_toFun := continuous_of_discreteTopology

private noncomputable def endOfContinuousMap {τ : X → X} (hcont : Continuous τ) : X →ₜ* X :=
  ((compactEvalEquiv X).symm : PontryaginDual (PontryaginDual X) →ₜ* X).comp
    ((PontryaginDual.map (dualEndOfContinuousMap hcont)).comp
      (compactEvalEquiv X : X →ₜ* PontryaginDual (PontryaginDual X)))

private lemma dual_endOfContinuousMap_apply {τ : X → X} (hcont : Continuous τ)
    (χ : PontryaginDual X) (x : X) :
    χ (endOfContinuousMap hcont x) =
      schefferChar ⟨fun y ↦ χ (τ y), χ.continuous.comp hcont⟩ x := by
  change χ ((compactEvalEquiv X).symm
    (PontryaginDual.map (dualEndOfContinuousMap hcont) (compactEvalEquiv X x))) = _
  rw [apply_compactEvalEquiv_symm]
  rfl

/-- **Equivariant Scheffer decomposition and one-parameter flow**: on a compact connected
Hausdorff abelian group $X$ with a continuous automorphic action of $G$, every continuous
$G$-equivariant map $\tau : X \to X$ splits as $\tau(x) = \alpha(x)\,\delta(x)\,\tau(1)$ where:
- $\alpha : X \toₜ* X$ is a continuous $G$-equivariant endomorphism;
- $\delta : X \to X$ is continuous, $G$-equivariant, and satisfies $\delta(1) = 1$;
- $\theta : \mathrm{Additive}(\widehat{X}) \to^+ C(X, \mathbb{R})$ satisfies $\theta_\chi(1) = 0$,
  $\chi(\delta(x)) = \exp(\theta_\chi(x))$, and $\theta_\chi(g \cdot x) = \theta_{g^{-1} \cdot
  \chi}(x)$;
- $(t, x) \mapsto \delta_t(x)$ is a continuous map $\mathbb{R} \times X \to X$ forming a
  $G$-equivariant one-parameter flow connecting $\delta_0 \equiv 1$ to $\delta_1 = \delta$. -/
theorem exists_schefferEquivariantDecomposition {τ : X → X} (hcont : Continuous τ)
    (hequiv : ∀ (g : G) (x : X), τ (g • x) = g • τ x) :
    ∃ (α : X →ₜ* X) (δ : X → X) (θ : Additive (PontryaginDual X) →+ C(X, ℝ))
      (flow : ℝ → X → X),
      (∀ x, τ x = α x * δ x * τ 1) ∧
      (∀ (g : G) (x : X), α (g • x) = g • α x) ∧
      Continuous δ ∧ δ 1 = 1 ∧ (∀ (g : G) (x : X), δ (g • x) = g • δ x) ∧
      (∀ χ, θ (Additive.ofMul χ) 1 = 0) ∧
      (∀ χ x, χ (δ x) = Circle.exp (θ (Additive.ofMul χ) x)) ∧
      (∀ (g : G) (χ : PontryaginDual X) (x : X),
        θ (Additive.ofMul χ) (g • x) = θ (Additive.ofMul (precompSMul g⁻¹ χ)) x) ∧
      Continuous (fun p : ℝ × X ↦ flow p.1 p.2) ∧
      (∀ x, flow 0 x = 1) ∧
      (∀ x, flow 1 x = δ x) ∧
      (∀ s t x, flow (s + t) x = flow s x * flow t x) ∧
      (∀ (t : ℝ) (g : G) (x : X), flow t (g • x) = g • flow t x) := by
  let τ₀ : X → X := fun x ↦ τ x * (τ 1)⁻¹
  have hτ₀_cont : Continuous τ₀ := hcont.mul continuous_const
  have hτ₀_one : τ₀ 1 = 1 := mul_inv_cancel (τ 1)
  have hτ1_fixed : ∀ g : G, g • τ 1 = τ 1 := fun g ↦ by
    simpa [smul_one] using (hequiv g 1).symm
  have hτ₀_equiv : ∀ (g : G) (x : X), τ₀ (g • x) = g • τ₀ x := fun g x ↦ by
    change τ (g • x) * (τ 1)⁻¹ = g • (τ x * (τ 1)⁻¹)
    rw [hequiv g x, smul_mul', smul_inv', hτ1_fixed g]
  let α : X →ₜ* X := endOfContinuousMap hτ₀_cont
  let δ : X → X := fun x ↦ τ₀ x * (α x)⁻¹
  have hδ_cont : Continuous δ := hτ₀_cont.mul α.continuous.inv
  have hδ_one : δ 1 = 1 := by simp [δ, hτ₀_one]
  let fχ : PontryaginDual X → C(X, Circle) := fun χ ↦ ⟨fun x ↦ χ (τ₀ x), χ.continuous.comp hτ₀_cont⟩
  have hfχ_one : ∀ χ : PontryaginDual X, fχ χ 1 = 1 := fun χ ↦ by
    change χ (τ₀ 1) = 1; rw [hτ₀_one, _root_.map_one]
  let θ : Additive (PontryaginDual X) →+ C(X, ℝ) :=
    { toFun := fun χ ↦ schefferPhase (fχ (Additive.toMul χ))
      map_zero' := by
        have hf1 : fχ (1 : PontryaginDual X) = 1 := by ext1 x; rfl
        change schefferPhase (fχ (1 : PontryaginDual X)) = 0
        rw [hf1, schefferPhase_zero_of_one]
      map_add' := fun χ₁ χ₂ ↦ by
        have hmul : fχ (Additive.toMul (χ₁ + χ₂)) =
            fχ (Additive.toMul χ₁) * fχ (Additive.toMul χ₂) := by
          ext1 x; rfl
        change schefferPhase (fχ (Additive.toMul (χ₁ + χ₂))) = _
        rw [hmul, schefferPhase_mul] }
  have hθ_one : ∀ χ : PontryaginDual X, θ (Additive.ofMul χ) 1 = 0 := fun χ ↦
    schefferPhase_one (fχ χ)
  have hθ_exp : ∀ (χ : PontryaginDual X) (x : X),
      χ (δ x) = Circle.exp (θ (Additive.ofMul χ) x) := fun χ x ↦ by
    change χ (τ₀ x * (α x)⁻¹) = Circle.exp (schefferPhase (fχ χ) x)
    rw [_root_.map_mul χ, _root_.map_inv χ, dual_endOfContinuousMap_apply hτ₀_cont χ x]
    have hfac := eq_mul_schefferChar_mul_exp_schefferPhase (fχ χ) x
    rw [hfχ_one χ, one_mul] at hfac
    have hfχ_val : fχ χ x = χ (τ₀ x) := rfl
    rw [hfχ_val] at hfac
    change χ (τ₀ x) * (schefferChar (fχ χ) x)⁻¹ = Circle.exp ((schefferPhase (fχ χ)) x)
    conv_lhs => rw [hfac]
    simp [mul_left_comm, mul_comm]
  have h_comp_smul : ∀ (g : G) (χ : PontryaginDual X),
      (fχ χ).comp (smulContinuousEnd g).toContinuousMap = fχ (precompSMul g⁻¹ χ) :=
    fun g χ ↦ ContinuousMap.ext fun x ↦ by
      change χ (τ₀ (g • x)) = χ ((g⁻¹)⁻¹ • τ₀ x)
      rw [inv_inv, hτ₀_equiv g x]
  have hα_equiv : ∀ (g : G) (x : X), α (g • x) = g • α x := fun g x ↦ by
    by_contra hne
    obtain ⟨χ, hχ⟩ := exists_apply_ne hne
    apply hχ
    have h1 : χ (α (g • x)) = schefferChar (fχ χ) (g • x) :=
      dual_endOfContinuousMap_apply hτ₀_cont χ (g • x)
    have h2 : χ (g • α x) = (precompSMul g⁻¹ χ) (α x) := by simp
    have h3 : (precompSMul g⁻¹ χ) (α x) = schefferChar (fχ (precompSMul g⁻¹ χ)) x :=
      dual_endOfContinuousMap_apply hτ₀_cont (precompSMul g⁻¹ χ) x
    rw [h1, h2, h3, ← h_comp_smul g χ, schefferChar_comp_continuousMonoidHom]
    rfl
  have hδ_equiv : ∀ (g : G) (x : X), δ (g • x) = g • δ x := fun g x ↦ by
    change τ₀ (g • x) * (α (g • x))⁻¹ = g • (τ₀ x * (α x)⁻¹)
    rw [hτ₀_equiv g x, hα_equiv g x, ← smul_inv', ← smul_mul']
  have hθ_equiv : ∀ (g : G) (χ : PontryaginDual X) (x : X),
      θ (Additive.ofMul χ) (g • x) = θ (Additive.ofMul (precompSMul g⁻¹ χ)) x := fun g χ x ↦ by
    change (schefferPhase (fχ χ)).comp (smulContinuousEnd g).toContinuousMap x =
      schefferPhase (fχ (precompSMul g⁻¹ χ)) x
    rw [← schefferPhase_comp_continuousMonoidHom, h_comp_smul]
  let Φ : ℝ × X → PontryaginDual (PontryaginDual X) := fun p ↦
    { toFun := fun χ ↦ Circle.exp (p.1 * θ (Additive.ofMul χ) p.2)
      map_one' := by
        rw [ofMul_one, θ.map_zero, ContinuousMap.zero_apply, mul_zero, Circle.exp_zero]
      map_mul' := fun χ₁ χ₂ ↦ by
        have hadd : θ (Additive.ofMul (χ₁ * χ₂)) =
            θ (Additive.ofMul χ₁) + θ (Additive.ofMul χ₂) :=
          θ.map_add (Additive.ofMul χ₁) (Additive.ofMul χ₂)
        rw [hadd, ContinuousMap.add_apply, mul_add, Circle.exp_add]
      continuous_toFun := continuous_of_discreteTopology }
  let eDual := discretePointwiseEquiv (PontryaginDual X)
  have hΦ_cont : Continuous Φ := by
    let ψ : ℝ × X → TopologicalGroup.PointwiseCharacterGroup (PontryaginDual X) :=
      fun p ↦ eDual (Φ p)
    have hψ_cont : Continuous ψ := by
      refine Continuous.subtype_mk ?_ _
      refine (PointwiseContinuousMap.continuous_iff_forall_eval).mpr fun χ ↦ ?_
      exact Circle.exp.continuous.comp
        (continuous_fst.mul ((θ (Additive.ofMul χ)).continuous.comp continuous_snd))
    have hΦ_eq : Φ = fun p ↦ eDual.symm (ψ p) :=
      funext fun p ↦ (eDual.symm_apply_apply (Φ p)).symm
    rw [hΦ_eq]
    exact eDual.symm.continuous.comp hψ_cont
  let flow : ℝ → X → X := fun t x ↦ (compactEvalEquiv X).symm (Φ (t, x))
  have hflow_cont : Continuous (fun p : ℝ × X ↦ flow p.1 p.2) :=
    (compactEvalEquiv X).symm.continuous.comp hΦ_cont
  have hflow_char : ∀ (t : ℝ) (x : X) (χ : PontryaginDual X),
      χ (flow t x) = Circle.exp (t * θ (Additive.ofMul χ) x) := fun t x χ ↦ by
    change χ ((compactEvalEquiv X).symm (Φ (t, x))) = _
    rw [apply_compactEvalEquiv_symm]
    rfl
  refine ⟨α, δ, θ, flow, fun x ↦ ?_, hα_equiv, hδ_cont, hδ_one, hδ_equiv, hθ_one, hθ_exp,
    hθ_equiv, hflow_cont, fun x ↦ ?_, fun x ↦ ?_, fun s t x ↦ ?_, fun t g x ↦ ?_⟩
  · change τ x = α x * (τ₀ x * (α x)⁻¹) * τ 1
    simp [τ₀, mul_assoc, mul_left_comm, mul_comm]
  · by_contra hne
    obtain ⟨χ, hχ⟩ := exists_apply_ne hne
    exact hχ (by simp [hflow_char])
  · by_contra hne
    obtain ⟨χ, hχ⟩ := exists_apply_ne hne
    apply hχ
    rw [hflow_char, one_mul, hθ_exp]
  · by_contra hne
    obtain ⟨χ, hχ⟩ := exists_apply_ne hne
    apply hχ
    rw [hflow_char, _root_.map_mul χ, hflow_char, hflow_char, add_mul, Circle.exp_add]
  · by_contra hne
    obtain ⟨χ, hχ⟩ := exists_apply_ne hne
    apply hχ
    rw [hflow_char, show χ (g • flow t x) = precompSMul g⁻¹ χ (flow t x) from by simp,
      hflow_char, hθ_equiv]

end CompactConnectedFlow

end EquivariantDecompositionAndFlow

section Witnesses

/-- Positive witness for Scheffer's theorem on `Circle`: `schefferChar` maps `zpowHom n` to
`zpowHom n`. -/
theorem schefferChar_zpowHom (n : ℤ) :
    schefferChar (ContinuousMonoidHom.toContinuousMap (zpowHom n)) = zpowHom n :=
  schefferChar_continuousMonoidHom (zpowHom n)

/-- Sharpness witness for connectedness in Scheffer's theorem: on the disconnected compact
abelian group `Multiplicative (ZMod 2)`, every element of `C(Multiplicative (ZMod 2), Circle)` has
a phase lift (discrete domain), so the nontrivial character `-1` of order `2` also admits a phase
lift and uniqueness of `χ` fails. -/
theorem not_unique_scheffer_zmod2 :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let χ : PontryaginDual (Multiplicative (ZMod 2)) :=
      { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
        map_one' := by simp
        map_mul' := fun a b ↦ by
          obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
          obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective b
          rcases (show a = 0 ∨ a = 1 by
              fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl) with rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 by
              fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl) with rfl | rfl <;>
          simp only [toAdd_mul, toAdd_ofAdd, add_zero, zero_add,
            show ((1 : ZMod 2) = 0) ↔ False by decide,
            show ((1 : ZMod 2) + 1 = 0) ↔ True by decide,
            ↓reduceIte, mul_one, mul_neg, neg_neg]
        continuous_toFun := continuous_of_discreteTopology }
    χ ≠ 1 ∧ (ContinuousMonoidHom.toContinuousMap χ).HasPhaseLift := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let χ : PontryaginDual (Multiplicative (ZMod 2)) :=
    { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
      map_one' := by simp
      map_mul' := fun a b ↦ by
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
        obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective b
        rcases (show a = 0 ∨ a = 1 by
            fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl) with rfl | rfl <;>
        rcases (show b = 0 ∨ b = 1 by
            fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl) with rfl | rfl <;>
        simp only [toAdd_mul, toAdd_ofAdd, add_zero, zero_add,
          show ((1 : ZMod 2) = 0) ↔ False by decide,
          show ((1 : ZMod 2) + 1 = 0) ↔ True by decide,
          ↓reduceIte, mul_one, mul_neg, neg_neg]
      continuous_toFun := continuous_of_discreteTopology }
  refine ⟨fun h1 ↦ ?_, ContinuousMap.hasPhaseLift_iff.mpr ⟨⟨fun g ↦
    if Multiplicative.toAdd g = 0 then 0 else Real.pi, continuous_of_discreteTopology⟩, fun g ↦ ?_⟩⟩
  · have hv := congrArg (fun f : PontryaginDual (Multiplicative (ZMod 2)) ↦
      f (Multiplicative.ofAdd (1 : ZMod 2))) h1
    change (if (1 : ZMod 2) = 0 then (1 : Circle) else -1) = 1 at hv
    have hc : ((-1 : Circle) : ℂ) = 1 := by
      have hv' : (((if (1 : ZMod 2) = 0 then (1 : Circle) else -1) : Circle) : ℂ) = 1 :=
        congrArg Subtype.val hv
      simpa using hv'
    norm_num at hc
  · obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    fin_cases a
    · change Circle.exp (if (0 : ZMod 2) = 0 then 0 else Real.pi) =
        if (0 : ZMod 2) = 0 then (1 : Circle) else -1
      simp
    · change Circle.exp (if (1 : ZMod 2) = 0 then 0 else Real.pi) =
        if (1 : ZMod 2) = 0 then (1 : Circle) else -1
      apply Circle.ext
      norm_num [Circle.coe_exp, Complex.exp_pi_mul_I]

end Witnesses

end PontryaginDual

end
