module

public import PaperLib.LinearAlgebra.Matrix.SymplecticPrimaryBounds

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic

/-!
# Type 1 Conjugate-Pair Primary Fiber Bound in $\mathrm{GSp}(2r, F)^\gamma$

This module proves the Type 1 primary characteristic-polynomial fiber bound for
$P = (p \tilde{p})^e$, where $p \in F[X]$ is monic irreducible of degree $d \ge 1$ with
$p(0) \ne 0$ and $p \ne \tilde{p} = \mathrm{gammaDual}\,\gamma\,p$. Free-orbit double counting
with $K = F[X]/(p)$ gives
$$\#\mathcal{F}(2de, (p\tilde{p})^e) \cdot \#\mathrm{GL}(e, K)
  = \#\mathrm{Sp}(2de, F) \cdot \#\mathrm{Nilp}(M_e(K)),$$
and combining with the nilpotent upper bound in `UnipotentCount` yields
$(|F| - 1)^{de} \cdot \#\mathcal{F}(2de, (p\tilde{p})^e) \le \#\mathrm{Sp}(2de, F)$.

## Main results

* `PaperLib.Matrix.card_isGSpMatrix_charpoly_conjPair_pow_le`: Type 1 primary bound.

## References

* N. Chavdarov, *The generic irreducibility of the numerator of the zeta function in a family of
  curves with large monodromy*, Duke Math. J. 87 (1997), no. 1, 151–180, §3.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Polynomial

section Type1

private def conjBlockOp {F K : Type*} [Field F] [Field K] [Algebra F K] {e : ℕ}
    (B₁ B₂ : _root_.Matrix (Fin e) (Fin e) K) :
    ((Fin e → K) × (Fin e → K)) →ₗ[F] ((Fin e → K) × (Fin e → K)) :=
  { toFun := fun x ↦ (B₁ *ᵥ x.1, B₂ *ᵥ x.2)
    map_add' := fun x₁ x₂ ↦
      Prod.ext (Matrix.mulVec_add B₁ x₁.1 x₂.1) (Matrix.mulVec_add B₂ x₁.2 x₂.2)
    map_smul' := fun c x ↦ Prod.ext
      (by change B₁ *ᵥ (c • x.1) = c • (B₁ *ᵥ x.1)
          rw [← algebraMap_smul K c x.1, ← algebraMap_smul K c (B₁ *ᵥ x.1), Matrix.mulVec_smul])
      (by change B₂ *ᵥ (c • x.2) = c • (B₂ *ᵥ x.2)
          rw [← algebraMap_smul K c x.2, ← algebraMap_smul K c (B₂ *ᵥ x.2), Matrix.mulVec_smul]) }

private theorem exists_conjPair_normal_form {F : Type*} [Field F]
    {γ : F} (hγ : γ ≠ 0) {p : F[X]} [Fact (Irreducible p)] (hmon : p.Monic) (hirr : Irreducible p)
    (hp0 : p.coeff 0 ≠ 0) (e : ℕ)
    (bW : Module.Basis (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e)) F
      ((Fin e → AdjoinRoot p) × (Fin e → AdjoinRoot p)))
    (hωW_eq : ∀ x y : (Fin e → AdjoinRoot p) × (Fin e → AdjoinRoot p),
      stdSympForm (p.natDegree * e) F (bW.repr x) (bW.repr y) =
        ∑ t : Fin e, Algebra.trace F (AdjoinRoot p) (x.2 t * y.1 t - x.1 t * y.2 t))
    (hcop_pp : IsCoprime p (gammaDual γ p))
    (hsep_pp : IsCoprime (p * gammaDual γ p) (Polynomial.derivative (p * gammaDual γ p)))
    (hB_unit : ∀ N : {N : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p) // IsNilpotent N},
      IsUnit (AdjoinRoot.root p • (1 : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p)) + N.1))
    {A : _root_.Matrix (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e))
      (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e)) F}
    (hAgsp : IsGSpMatrix (p.natDegree * e) γ A) (hAchar : A.charpoly = (p * gammaDual γ p) ^ e) :
    ∃ (gP : symplecticGroup (Fin (p.natDegree * e)) F)
      (N : {N : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p) // IsNilpotent N}),
      A * gP.1 = gP.1 * LinearMap.toMatrix bW bW
        (conjBlockOp (hB_unit N).unit.1
          (algebraMap F (AdjoinRoot p) γ • ((hB_unit N).unit⁻¹).1ᵀ)) := by
  classical
  let d : ℕ := p.natDegree
  let r : ℕ := d * e
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hirr))
  let K := AdjoinRoot p
  let α : K := AdjoinRoot.root p
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  let bK : Module.Basis (Fin d) F K := pb.basis
  have : FiniteDimensional F K := pb.finite
  let W := (Fin e → K) × (Fin e → K)
  let V := Fin r ⊕ Fin r → F
  let G := symplecticGroup (Fin r) F
  let NilpK := {N : _root_.Matrix (Fin e) (Fin e) K // IsNilpotent N}
  have hp'0 : (gammaDual γ p).coeff 0 ≠ 0 := by
    rw [gammaDual_coeff_zero, hmon.leadingCoeff, one_mul]
    exact mul_ne_zero (inv_ne_zero hp0) (pow_ne_zero _ hγ)
  have hself_pp : gammaDual γ (p * gammaDual γ p) = p * gammaDual γ p := by
    rw [gammaDual_mul γ hp0 hp'0, gammaDual_involutive hγ hmon hp0, mul_comm]
  have hpp0 : (p * gammaDual γ p).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hp0 hp'0
  obtain ⟨S, U, hSgsp, hS_ann, _, hU_nil, hcomm_SU, hAU, _⟩ :=
    semisimple_part_isGSpMatrix_and_unipotent hγ hpp0 hself_pp hsep_pp hAgsp
      (by rw [← hAchar]; exact Matrix.aeval_self_charpoly A)
  have hcomm_AS : Commute A S := by rw [hAU]; exact (Commute.refl S).mul_left hcomm_SU.symm
  let V₁ : Submodule F V := LinearMap.ker (Matrix.toLin' (Polynomial.aeval S p))
  let V₂ : Submodule F V := LinearMap.ker (Matrix.toLin' (Polynomial.aeval S (gammaDual γ p)))
  have hV1_mem : ∀ x, x ∈ V₁ → Polynomial.aeval S p *ᵥ x = 0 := fun _ hx ↦ hx
  have hV2_mem : ∀ y, y ∈ V₂ → Polynomial.aeval S (gammaDual γ p) *ᵥ y = 0 := fun _ hy ↦ hy
  obtain ⟨u_bez, v_bez, huv_bez⟩ := hcop_pp
  have hS_prod : Polynomial.aeval S p * Polynomial.aeval S (gammaDual γ p) = 0 := by
    rw [← map_mul]; exact hS_ann
  have hS_bez : Polynomial.aeval S u_bez * Polynomial.aeval S p +
      Polynomial.aeval S v_bez * Polynomial.aeval S (gammaDual γ p) = 1 := by
    simpa [map_add, map_mul] using congrArg (Polynomial.aeval S) huv_bez
  have hV_sup : V₁ ⊔ V₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hv1 : (Polynomial.aeval S v_bez * Polynomial.aeval S (gammaDual γ p)) *ᵥ x ∈ V₁ := by
      change Polynomial.aeval S p *ᵥ _ = 0
      rw [Matrix.mulVec_mulVec]
      have hcomm : Polynomial.aeval S p *
          (Polynomial.aeval S v_bez * Polynomial.aeval S (gammaDual γ p)) =
          Polynomial.aeval S v_bez *
            (Polynomial.aeval S p * Polynomial.aeval S (gammaDual γ p)) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 1; ring
      rw [hcomm, hS_prod, Matrix.mul_zero, Matrix.zero_mulVec]
    have hv2 : (Polynomial.aeval S u_bez * Polynomial.aeval S p) *ᵥ x ∈ V₂ := by
      change Polynomial.aeval S (gammaDual γ p) *ᵥ _ = 0
      rw [Matrix.mulVec_mulVec]
      have hcomm : Polynomial.aeval S (gammaDual γ p) *
          (Polynomial.aeval S u_bez * Polynomial.aeval S p) =
          Polynomial.aeval S u_bez *
            (Polynomial.aeval S p * Polynomial.aeval S (gammaDual γ p)) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 1; ring
      rw [hcomm, hS_prod, Matrix.mul_zero, Matrix.zero_mulVec]
    have hx : x = (Polynomial.aeval S v_bez * Polynomial.aeval S (gammaDual γ p)) *ᵥ x +
        (Polynomial.aeval S u_bez * Polynomial.aeval S p) *ᵥ x := by
      rw [← Matrix.add_mulVec, add_comm, hS_bez, Matrix.one_mulVec]
    rw [hx]; exact Submodule.add_mem_sup hv1 hv2
  have hp_star_V2 : ∀ y ∈ V₂, Polynomial.aeval (sympAdjoint S) p *ᵥ y = 0 := fun y hy2 ↦
    aeval_sympAdjoint_mulVec_eq_zero_of_gammaDual hγ hSgsp hp0 hy2
  have hp'_star_V1 : ∀ x ∈ V₁, Polynomial.aeval (sympAdjoint S) (gammaDual γ p) *ᵥ x = 0 := by
    intro x hx1
    apply aeval_sympAdjoint_mulVec_eq_zero_of_gammaDual hγ hSgsp hp'0
    rwa [gammaDual_involutive hγ hmon hp0]
  have hV1_iso : ∀ x ∈ V₁, ∀ y ∈ V₁, stdSympForm r F x y = 0 := by
    intro x hx1 y hy1
    have hy_eq : y = (Polynomial.aeval S v_bez * Polynomial.aeval S (gammaDual γ p)) *ᵥ y := by
      have h1 : (Polynomial.aeval S u_bez * Polynomial.aeval S p +
          Polynomial.aeval S v_bez * Polynomial.aeval S (gammaDual γ p)) *ᵥ y = y := by
        rw [hS_bez, Matrix.one_mulVec]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hV1_mem y hy1,
        Matrix.mulVec_zero, zero_add] at h1
      exact h1.symm
    rw [hy_eq,
      ← sympAdjoint_sympAdjoint (Polynomial.aeval S v_bez * Polynomial.aeval S (gammaDual γ p)),
      ← stdSympForm_mulVec_left, sympAdjoint_mul, sympAdjoint_aeval, sympAdjoint_aeval]
    have hcomm : Polynomial.aeval (sympAdjoint S) (gammaDual γ p) *
        Polynomial.aeval (sympAdjoint S) v_bez =
        Polynomial.aeval (sympAdjoint S) v_bez *
          Polynomial.aeval (sympAdjoint S) (gammaDual γ p) := by
      rw [← map_mul, ← map_mul]; congr 1; exact mul_comm _ _
    rw [hcomm, ← Matrix.mulVec_mulVec, hp'_star_V1 x hx1, Matrix.mulVec_zero]
    simp
  have hV2_iso : ∀ x ∈ V₂, ∀ y ∈ V₂, stdSympForm r F x y = 0 := by
    intro x hx2 y hy2
    have hy_eq : y = (Polynomial.aeval S u_bez * Polynomial.aeval S p) *ᵥ y := by
      have h1 : (Polynomial.aeval S u_bez * Polynomial.aeval S p +
          Polynomial.aeval S v_bez * Polynomial.aeval S (gammaDual γ p)) *ᵥ y = y := by
        rw [hS_bez, Matrix.one_mulVec]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hV2_mem y hy2,
        Matrix.mulVec_zero, add_zero] at h1
      rw [Matrix.mulVec_mulVec] at h1
      exact h1.symm
    rw [hy_eq, ← sympAdjoint_sympAdjoint (Polynomial.aeval S u_bez * Polynomial.aeval S p),
      ← stdSympForm_mulVec_left, sympAdjoint_mul, sympAdjoint_aeval, sympAdjoint_aeval]
    have hcomm : Polynomial.aeval (sympAdjoint S) p * Polynomial.aeval (sympAdjoint S) u_bez =
        Polynomial.aeval (sympAdjoint S) u_bez * Polynomial.aeval (sympAdjoint S) p := by
      rw [← map_mul, ← map_mul]; congr 1; exact mul_comm _ _
    rw [hcomm, ← Matrix.mulVec_mulVec, hp_star_V2 x hx2, Matrix.mulVec_zero]
    simp
  let pairToDual : V₂ →ₗ[F] Module.Dual F V₁ :=
    { toFun := fun y ↦ (stdSympForm r F y.1).comp V₁.subtype
      map_add' := fun y₁ y₂ ↦ by ext x; simp
      map_smul' := fun c y ↦ by ext x; simp }
  have hpair_inj : Function.Injective pairToDual := by
    rw [injective_iff_map_eq_zero]
    intro y hy; apply Subtype.ext; apply stdSympForm_nondegenerate; intro z
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp (hV_sup ▸ Submodule.mem_top (x := z))
    have h1 : stdSympForm r F y.1 z₁ = 0 := LinearMap.congr_fun hy ⟨z₁, hz₁⟩
    rw [map_add, h1, hV2_iso y.1 y.2 z₂ hz₂, add_zero]
  let pairToDual' : V₁ →ₗ[F] Module.Dual F V₂ :=
    { toFun := fun x ↦ (stdSympForm r F x.1).comp V₂.subtype
      map_add' := fun x₁ x₂ ↦ by ext y; simp
      map_smul' := fun c x ↦ by ext y; simp }
  have hpair'_inj : Function.Injective pairToDual' := by
    rw [injective_iff_map_eq_zero]
    intro x hx; apply Subtype.ext; apply stdSympForm_nondegenerate; intro z
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp (hV_sup ▸ Submodule.mem_top (x := z))
    have h2 : stdSympForm r F x.1 z₂ = 0 := LinearMap.congr_fun hx ⟨z₂, hz₂⟩
    rw [map_add, hV1_iso x.1 x.2 z₁ hz₁, h2, zero_add]
  have hV_inf : V₁ ⊓ V₂ = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    have : x = (Polynomial.aeval S u_bez * Polynomial.aeval S p +
        Polynomial.aeval S v_bez * Polynomial.aeval S (gammaDual γ p)) *ᵥ x := by
      rw [hS_bez, Matrix.one_mulVec]
    rw [this, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hV1_mem x hx1, hV2_mem x hx2, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    exact Submodule.zero_mem ⊥
  have hdim_V1_le : Module.finrank F V₁ ≤ Module.finrank F V₂ :=
    (LinearMap.finrank_le_finrank_of_injective hpair'_inj).trans_eq Subspace.dual_finrank_eq
  have hdim_V2_le : Module.finrank F V₂ ≤ Module.finrank F V₁ :=
    (LinearMap.finrank_le_finrank_of_injective hpair_inj).trans_eq Subspace.dual_finrank_eq
  have hdim_sum : Module.finrank F V₁ + Module.finrank F V₂ = 2 * r := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [hV_sup, hV_inf, finrank_top, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_fin] at h1
    omega
  have hdim_V1 : Module.finrank F V₁ = r := by omega
  have hdim_V2 : Module.finrank F V₂ = r := by omega
  have hpair_bij : Function.Bijective pairToDual :=
    ⟨hpair_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, hdim_V1, hdim_V2])).mp hpair_inj⟩
  have hS_V1 : ∀ x ∈ V₁, S *ᵥ x ∈ V₁ := fun x hx ↦ by
    change Polynomial.aeval S p *ᵥ (S *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, (commute_aeval_left (Commute.refl S) p).eq, ← Matrix.mulVec_mulVec,
      hV1_mem x hx, Matrix.mulVec_zero]
  have hSstar_V2 : ∀ y ∈ V₂, sympAdjoint S *ᵥ y ∈ V₂ := fun y hy ↦ by
    change Polynomial.aeval S (gammaDual γ p) *ᵥ (sympAdjoint S *ᵥ y) = 0
    have hcomm : Commute S (sympAdjoint S) := by
      change S * sympAdjoint S = sympAdjoint S * S
      rw [hSgsp.mul_sympAdjoint hγ, isGSpMatrix_iff_sympAdjoint_mul.mp hSgsp]
    rw [Matrix.mulVec_mulVec, (commute_aeval_left hcomm (gammaDual γ p)).eq,
      ← Matrix.mulVec_mulVec, hV2_mem y hy, Matrix.mulVec_zero]
  let fS1 : V₁ →ₗ[F] V₁ :=
    { toFun := fun x ↦ ⟨S *ᵥ x.1, hS_V1 x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add S x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul S c x.1) }
  let fS2 : V₂ →ₗ[F] V₂ :=
    { toFun := fun y ↦ ⟨sympAdjoint S *ᵥ y.1, hSstar_V2 y.1 y.2⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul _ c x.1) }
  have hfS1_p : Polynomial.aeval fS1 p = 0 := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [aeval_restrict_mulVec hS_V1 p ⟨x, hx⟩]; exact hx
  have hfS2_p : Polynomial.aeval fS2 p = 0 := by
    apply LinearMap.ext; rintro ⟨y, hy⟩; apply Subtype.ext
    rw [aeval_restrict_mulVec hSstar_V2 p ⟨y, hy⟩]; exact hp_star_V2 y hy
  let act1 : K →ₐ[F] Module.End F V₁ := adjoinRootLiftAlgHom p fS1 hfS1_p
  let act2 : K →ₐ[F] Module.End F V₂ := adjoinRootLiftAlgHom p fS2 hfS2_p
  let : Module K V₁ := Module.compHom V₁ act1.toRingHom
  let : IsScalarTower F K V₁ := IsScalarTower.of_algebraMap_smul fun c x ↦ by
    change act1 (algebraMap F K c) x = c • x; rw [act1.commutes]; rfl
  have hK_dim1 : Module.finrank K V₁ = e := by
    have hmul := Module.finrank_mul_finrank F K V₁
    rw [Module.finrank_eq_card_basis bK, Fintype.card_fin, hdim_V1] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  have : FiniteDimensional K V₁ := Module.Finite.of_restrictScalars_finite F K V₁
  let bV1 : Module.Basis (Fin e) K V₁ := (Module.finBasis K V₁).reindex (finCongr hK_dim1)
  have hω_act : ∀ (c : K) (y : V₂) (x : V₁),
      stdSympForm r F (act2 c y).1 x.1 = stdSympForm r F y.1 (act1 c x).1 := by
    intro c y x
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective c
    rw [← AdjoinRoot.aeval_eq q, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      adjoinRootLiftAlgHom_root, adjoinRootLiftAlgHom_root,
      aeval_restrict_mulVec hS_V1 q x, aeval_restrict_mulVec hSstar_V2 q y,
      stdSympForm_mulVec_left, sympAdjoint_aeval, sympAdjoint_sympAdjoint]
  let ePair := LinearEquiv.ofBijective pairToDual hpair_bij
  let vB : Fin e → V₂ := fun t ↦
    ePair.symm ((Algebra.trace F K).comp ((bV1.coord t).restrictScalars F))
  have hvB_pair : ∀ (t : Fin e) (x : V₁),
      stdSympForm r F (vB t).1 x.1 = Algebra.trace F K (bV1.repr x t) := fun t x ↦
    LinearMap.congr_fun (ePair.apply_symm_apply
      ((Algebra.trace F K).comp ((bV1.coord t).restrictScalars F))) x
  let φW : W →ₗ[F] V :=
    { toFun := fun x ↦
        (∑ t : Fin e, (x.1 t • bV1 t).1) + ∑ t : Fin e, (act2 (x.2 t) (vB t)).1
      map_add' := fun x₁ x₂ ↦ by
        dsimp only [W]
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Submodule.coe_add, map_add,
          LinearMap.add_apply, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x ↦ by
        dsimp only [W]
        simp only [smul_add, Finset.smul_sum, RingHom.id_apply]
        congr 1
        · refine Finset.sum_congr rfl fun t _ ↦ by
            change ((c • x.1 t) • bV1 t).1 = c • (x.1 t • bV1 t).1
            rw [smul_assoc]; rfl
        · refine Finset.sum_congr rfl fun t _ ↦ by
            change (act2 (c • x.2 t) (vB t)).1 = c • (act2 (x.2 t) (vB t)).1
            have : act2 (c • x.2 t) (vB t) = c • act2 (x.2 t) (vB t) := by
              rw [Algebra.smul_def, map_mul, act2.commutes]; rfl
            rw [this]; rfl }
  have hφW_ω : ∀ x y : W,
      stdSympForm r F (φW x) (φW y) =
        ∑ t : Fin e, Algebra.trace F K (x.2 t * y.1 t - x.1 t * y.2 t) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    have hmem1 : ∀ u : Fin e → K, (∑ t : Fin e, (u t • bV1 t).1) ∈ V₁ := fun u ↦
      Submodule.sum_mem V₁ fun t _ ↦ (u t • bV1 t).2
    have hmem2 : ∀ v : Fin e → K, (∑ t : Fin e, (act2 (v t) (vB t)).1) ∈ V₂ := fun v ↦
      Submodule.sum_mem V₂ fun t _ ↦ (act2 (v t) (vB t)).2
    have hcross : ∀ (v u : Fin e → K),
        stdSympForm r F (∑ s : Fin e, (act2 (v s) (vB s)).1) (∑ t : Fin e, (u t • bV1 t).1) =
          ∑ t : Fin e, Algebra.trace F K (v t * u t) := by
      intro v u
      rw [map_sum (stdSympForm r F), LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsum : (∑ t : Fin e, u t • bV1 t).1 = ∑ t : Fin e, (u t • bV1 t).1 := by
        simp only [Submodule.coe_sum]
      rw [← hsum, hω_act, hvB_pair]
      have hrep : bV1.repr (act1 (v s) (∑ t : Fin e, u t • bV1 t)) s = v s * u s := by
        change bV1.repr (v s • ∑ t : Fin e, u t • bV1 t) s = v s * u s
        simp [map_smul, map_sum, Finsupp.single_apply]
      rw [hrep]
    dsimp only [φW, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_add (stdSympForm r F), LinearMap.add_apply, map_add, map_add,
      hV1_iso _ (hmem1 u₁) _ (hmem1 u₂), hV2_iso _ (hmem2 v₁) _ (hmem2 v₂),
      zero_add, add_zero, hcross v₁ u₂,
      stdSympForm_skew (∑ t, (act2 (v₂ t) (vB t)).1), hcross v₂ u₁,
      add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by rw [map_sub, mul_comm (v₂ t)]
  let P : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F :=
    Matrix.of fun i j ↦ φW (bW j) i
  have hP_mulVec : ∀ x : W, P *ᵥ bW.repr x = φW x := fun x ↦ by
    conv_rhs => rw [← bW.sum_repr x]
    rw [map_sum]; ext i
    rw [Finset.sum_apply]
    simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hP_symp : P ∈ symplecticGroup (Fin r) F := by
    rw [SymplecticGroup.mem_iff']
    ext i j
    have h1 := hφW_ω (bW i) (bW j)
    rw [← hωW_eq, ← hP_mulVec (bW i), ← hP_mulVec (bW j)] at h1
    simp only [Module.Basis.repr_self, stdSympForm_apply] at h1
    have hL : dotProduct (P *ᵥ Finsupp.single i (1 : F))
        (_root_.Matrix.J (Fin r) F *ᵥ (P *ᵥ Finsupp.single j 1)) =
        (Pᵀ * _root_.Matrix.J (Fin r) F * P) i j := by
      conv_lhs => rw [← Matrix.transpose_transpose P, Matrix.mulVec_transpose]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.transpose_transpose]
      simp [dotProduct, Matrix.mulVec, Finsupp.single_apply]
    have hR : dotProduct (Finsupp.single i (1 : F))
        (_root_.Matrix.J (Fin r) F *ᵥ Finsupp.single j 1) =
        _root_.Matrix.J (Fin r) F i j := by
      simp [dotProduct, Matrix.mulVec, Finsupp.single_apply]
    exact hL.symm.trans (h1.trans hR)
  let gP : G := ⟨P, hP_symp⟩
  have hA_V1 : ∀ x ∈ V₁, A *ᵥ x ∈ V₁ := fun x hx ↦ by
    change Polynomial.aeval S p *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, (commute_aeval_left hcomm_AS.symm p).eq, ← Matrix.mulVec_mulVec,
      hV1_mem x hx, Matrix.mulVec_zero]
  let fA1 : V₁ →ₗ[K] V₁ :=
    { toFun := fun x ↦ ⟨A *ᵥ x.1, hA_V1 x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add A x.1 y.1)
      map_smul' := fun c x ↦ by
        obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective c
        apply Subtype.ext
        change A *ᵥ (act1 (AdjoinRoot.mk p q) x).1 = (act1 (AdjoinRoot.mk p q) ⟨A *ᵥ x.1, _⟩).1
        rw [← AdjoinRoot.aeval_eq q, ← Polynomial.aeval_algHom_apply, adjoinRootLiftAlgHom_root,
          aeval_restrict_mulVec hS_V1 q x, aeval_restrict_mulVec hS_V1 q ⟨A *ᵥ x.1, _⟩,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (commute_aeval_right hcomm_AS q).eq] }
  let Bmat : _root_.Matrix (Fin e) (Fin e) K := LinearMap.toMatrix bV1 bV1 fA1
  let Nmat : _root_.Matrix (Fin e) (Fin e) K := Bmat - α • 1
  have hNmat_nil : IsNilpotent Nmat := by
    let fN : Module.End K V₁ := fA1 - α • 1
    have hfN : IsNilpotent fN := by
      obtain ⟨k, hk⟩ := hU_nil
      refine ⟨k, ?_⟩
      refine LinearMap.ext fun x ↦ Subtype.ext ?_
      have hdiff : ∀ z : V₁, (fN z).1 = (A - S) *ᵥ z.1 := fun z ↦ by
        change A *ᵥ z.1 - (act1 α z).1 = (A - S) *ᵥ z.1
        rw [adjoinRootLiftAlgHom_root]; simp [fS1, Matrix.sub_mulVec]
      have hpow : ∀ t : ℕ, ((fN ^ t) x).1 = (A - S) ^ t *ᵥ x.1 := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, hdiff, iht, Matrix.mulVec_mulVec]
      have hAS_pow : (A - S) ^ k = 0 := by
        have hAS : A - S = S * (U - 1) := by rw [Matrix.mul_sub, Matrix.mul_one, ← hAU]
        rw [hAS, (hcomm_SU.sub_right (Commute.one_right S)).mul_pow, hk, Matrix.mul_zero]
      rw [hpow k, hAS_pow, Matrix.zero_mulVec]; rfl
    obtain ⟨k, hk⟩ := hfN
    refine ⟨k, ?_⟩
    have h1 : Nmat = LinearMap.toMatrixAlgEquiv bV1 fN := by
      dsimp only [Nmat, Bmat, fN]
      rw [map_sub, map_smul, map_one]; rfl
    rw [h1, ← map_pow, hk, map_zero]
  let N : NilpK := ⟨Nmat, hNmat_nil⟩
  refine ⟨gP, N, ?_⟩
  have hB_eq : (hB_unit N).unit.1 = Bmat := by
    rw [(hB_unit N).unit_spec]; exact add_sub_cancel (α • 1) Bmat
  have hA_phi : ∀ w : W,
      A *ᵥ φW w = φW (conjBlockOp (F := F) (hB_unit N).unit.1
        (algebraMap F K γ • ((hB_unit N).unit⁻¹).1ᵀ) w) := by
    intro ⟨u, v⟩
    have hAu : ∀ u₀ : Fin e → K, A *ᵥ φW (u₀, 0) = φW (Bmat *ᵥ u₀, 0) := fun u₀ ↦ by
      have h1 : φW (u₀, 0) = (bV1.repr.symm (Finsupp.equivFunOnFinite.symm u₀)).1 := by
        simp [φW, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_fintype]
      have h2 : φW (Bmat *ᵥ u₀, 0) =
          (fA1 (bV1.repr.symm (Finsupp.equivFunOnFinite.symm u₀))).1 := by
        have h3 : Bmat *ᵥ u₀ =
            bV1.repr (fA1 (bV1.repr.symm (Finsupp.equivFunOnFinite.symm u₀))) := by
          simpa [Bmat] using LinearMap.toMatrix_mulVec_repr bV1 bV1 fA1
            (bV1.repr.symm (Finsupp.equivFunOnFinite.symm u₀))
        rw [h3]
        simp only [φW, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_zero,
          LinearMap.zero_apply, ZeroMemClass.coe_zero, Finset.sum_const_zero, add_zero]
        rw [← Submodule.coe_sum]
        exact congrArg Subtype.val
          (bV1.sum_repr (fA1 (bV1.repr.symm (Finsupp.equivFunOnFinite.symm u₀))))
      rw [h1, h2]; rfl
    have hA_V2 : ∀ y ∈ V₂, A *ᵥ y ∈ V₂ := fun y hy ↦ by
      change Polynomial.aeval S (gammaDual γ p) *ᵥ (A *ᵥ y) = 0
      rw [Matrix.mulVec_mulVec, (commute_aeval_left hcomm_AS.symm (gammaDual γ p)).eq,
        ← Matrix.mulVec_mulVec, hV2_mem y hy, Matrix.mulVec_zero]
    have hAv : A *ᵥ φW (0, v) =
        φW (0, (algebraMap F K γ • ((hB_unit N).unit⁻¹).1ᵀ) *ᵥ v) := by
      apply sub_eq_zero.mp
      apply stdSympForm_nondegenerate
      intro z
      let z' : W := bW.repr.symm (Finsupp.equivFunOnFinite.symm ((gP⁻¹).1 *ᵥ z))
      have hz_eq : z = φW z' := by
        have hP_inv : P * (gP⁻¹).1 = 1 := congrArg (fun x : G ↦ x.1) (mul_inv_cancel gP)
        rw [← hP_mulVec z']
        have h1 : bW.repr z' = Finsupp.equivFunOnFinite.symm ((gP⁻¹).1 *ᵥ z) :=
          bW.repr.apply_symm_apply _
        rw [h1]
        change z = P *ᵥ ((gP⁻¹).1 *ᵥ z)
        rw [Matrix.mulVec_mulVec, hP_inv, Matrix.one_mulVec]
      rw [hz_eq]
      rcases z' with ⟨u', v'⟩
      have hmem2_L : A *ᵥ φW (0, v) ∈ V₂ :=
        hA_V2 _ (by
          simp only [φW, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul,
            ZeroMemClass.coe_zero, Finset.sum_const_zero, zero_add]
          exact Submodule.sum_mem V₂ fun t _ ↦ (act2 (v t) (vB t)).2)
      have hmem2_R : φW (0, (algebraMap F K γ • ((hB_unit N).unit⁻¹).1ᵀ) *ᵥ v) ∈ V₂ := by
        simp only [φW, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul,
          ZeroMemClass.coe_zero, Finset.sum_const_zero, zero_add]
        exact Submodule.sum_mem V₂ fun t _ ↦ (act2 _ (vB t)).2
      have hz_split : φW (u', v') = φW (u', 0) + φW (0, v') := by
        rw [← map_add]; congr 1; exact Prod.ext (add_zero u').symm (zero_add v').symm
      rw [hz_split, map_add, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
      have hv'_mem : φW (0, v') ∈ V₂ := by
        simp only [φW, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul,
          ZeroMemClass.coe_zero, Finset.sum_const_zero, zero_add]
        exact Submodule.sum_mem V₂ fun t _ ↦ (act2 (v' t) (vB t)).2
      rw [hV2_iso _ hmem2_L _ hv'_mem, hV2_iso _ hmem2_R _ hv'_mem, sub_self, add_zero]
      let u'' : Fin e → K := ((hB_unit N).unit⁻¹).1 *ᵥ u'
      have hu'_eq : Bmat *ᵥ u'' = u' := by
        dsimp only [u'']; rw [Matrix.mulVec_mulVec, ← hB_eq, Units.mul_inv, Matrix.one_mulVec]
      have hL : stdSympForm r F (A *ᵥ φW (0, v)) (φW (u', 0)) =
          γ * ∑ t : Fin e, Algebra.trace F K (v t * u'' t) := by
        rw [← hu'_eq, ← hAu u'', stdSympForm_gsp hAgsp, hφW_ω]; simp
      have hR : stdSympForm r F
          (φW (0, (algebraMap F K γ • ((hB_unit N).unit⁻¹).1ᵀ) *ᵥ v)) (φW (u', 0)) =
          γ * ∑ t : Fin e, Algebra.trace F K (v t * u'' t) := by
        rw [hφW_ω]
        simp only [Pi.zero_apply, zero_mul, sub_zero, ← map_sum]
        rw [← smul_eq_mul, ← map_smul]
        congr 1
        have h1 : ∑ t : Fin e,
            ((algebraMap F K γ • ((hB_unit N).unit⁻¹).1ᵀ) *ᵥ v) t * u' t =
            dotProduct ((algebraMap F K γ • ((hB_unit N).unit⁻¹).1ᵀ) *ᵥ v) u' := rfl
        rw [h1, Matrix.smul_mulVec, smul_dotProduct, Matrix.mulVec_transpose,
          ← Matrix.dotProduct_mulVec]
        simp [Algebra.smul_def, u'', dotProduct]
      rw [hL, hR, sub_self]
    have hsplit : (u, v) = (u, 0) + (0, v) := Prod.ext (add_zero u).symm (zero_add v).symm
    conv_lhs => rw [hsplit, map_add, Matrix.mulVec_add, hAu u, hAv, ← map_add]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, add_zero, hB_eq]; rfl
    · rw [Prod.snd_add, zero_add]; rfl
  ext i j
  have h1 := congrFun (hA_phi (bW j)) i
  have hL : (A * P) i j = (A *ᵥ φW (bW j)) i := by
    simp [Matrix.mul_apply, P, Matrix.mulVec, dotProduct]
  have hR : (P * LinearMap.toMatrix bW bW
      (conjBlockOp (F := F) (hB_unit N).unit.1 (algebraMap F K γ • ((hB_unit N).unit⁻¹).1ᵀ))) i j =
      (φW (conjBlockOp (F := F) (hB_unit N).unit.1
        (algebraMap F K γ • ((hB_unit N).unit⁻¹).1ᵀ) (bW j))) i := by
    rw [← hP_mulVec]
    have hrepr := LinearMap.toMatrix_mulVec_repr bW bW
      (conjBlockOp (F := F) (hB_unit N).unit.1
        (algebraMap F K γ • ((hB_unit N).unit⁻¹).1ᵀ)) (bW j)
    rw [← hrepr]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  exact hL.trans (h1.trans hR.symm)

private theorem charpoly_conjBlockOp_eq {F : Type*} [Field F]
    {γ : F} (hγ : γ ≠ 0) {p : F[X]} [Fact (Irreducible p)] (hmon : p.Monic) (hirr : Irreducible p)
    (hp0 : p.coeff 0 ≠ 0) (e : ℕ)
    (bW : Module.Basis (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e)) F
      ((Fin e → AdjoinRoot p) × (Fin e → AdjoinRoot p)))
    (hbW_inl : ∀ (x : (Fin e → AdjoinRoot p) × (Fin e → AdjoinRoot p))
      (i : Fin (p.natDegree * e)), x.1 = 0 → bW.repr x (Sum.inl i) = 0)
    (hbW_inr : ∀ (x : (Fin e → AdjoinRoot p) × (Fin e → AdjoinRoot p))
      (i : Fin (p.natDegree * e)), x.2 = 0 → bW.repr x (Sum.inr i) = 0)
    (hbW_symm_inl : ∀ i : Fin (p.natDegree * e), (bW (Sum.inl i)).2 = 0)
    (hbW_symm_inr : ∀ j : Fin (p.natDegree * e), (bW (Sum.inr j)).1 = 0)
    (hbW_symm_zero_inr : ∀ x' : Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e) → F,
      (∀ j, x' (Sum.inr j) = 0) → (bW.repr.symm (Finsupp.equivFunOnFinite.symm x')).2 = 0)
    (uB : (_root_.Matrix (Fin e) (Fin e) (AdjoinRoot p))ˣ)
    (N : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p)) (hN : IsNilpotent N)
    (huB : uB.1 = AdjoinRoot.root p • 1 + N)
    (hgsp : IsGSpMatrix (p.natDegree * e) γ
      (LinearMap.toMatrix bW bW
        (conjBlockOp uB.1 (algebraMap F (AdjoinRoot p) γ • (uB⁻¹).1ᵀ)))) :
    (LinearMap.toMatrix bW bW
      (conjBlockOp uB.1 (algebraMap F (AdjoinRoot p) γ • (uB⁻¹).1ᵀ))).charpoly =
      (p * gammaDual γ p) ^ e := by
  let d : ℕ := p.natDegree
  let r : ℕ := d * e
  let K := AdjoinRoot p
  let α : K := AdjoinRoot.root p
  let W := (Fin e → K) × (Fin e → K)
  let Binv : _root_.Matrix (Fin e) (Fin e) K := (uB⁻¹).1
  let M : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F :=
    LinearMap.toMatrix bW bW (conjBlockOp (F := F) uB.1 (algebraMap F K γ • Binvᵀ))
  let M₁ : _root_.Matrix (Fin r) (Fin r) F := M.toBlocks₁₁
  let M₂ : _root_.Matrix (Fin r) (Fin r) F := M.toBlocks₂₂
  have hα_p : Polynomial.aeval α p = 0 := by
    rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root p
  have hblk : M = Matrix.fromBlocks M₁ 0 0 M₂ := by
    ext (i | i) (j | j)
    · rfl
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      dsimp only [M]
      rw [LinearMap.toMatrix_apply]
      exact hbW_inl _ i (by simp [conjBlockOp, hbW_symm_inr j])
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      dsimp only [M]
      rw [LinearMap.toMatrix_apply]
      exact hbW_inr _ i (by simp [conjBlockOp, hbW_symm_inl j])
    · rfl
  have hB1_nil : IsNilpotent (Polynomial.aeval uB.1 p) := by
    rw [huB]; exact isNilpotent_aeval_smul_add_of_isNilpotent hα_p hN
  obtain ⟨k₁, hk₁⟩ := hB1_nil
  have hM1_p : Polynomial.aeval M₁ (p ^ k₁) = 0 := by
    have hM_pow : ∀ q : F[X], (Polynomial.aeval M q).toBlocks₁₁ = Polynomial.aeval M₁ q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, ← ih₁, ← ih₂]; rfl
      | monomial m c =>
        have hpow : ∀ t : ℕ, (M ^ t).toBlocks₁₁ = M₁ ^ t := by
          intro t
          induction t with
          | zero => ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
          | succ t iht =>
            rw [pow_succ, pow_succ, ← iht]
            ext i j
            simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type]
            have hz : ∑ a₂ : Fin r, (M ^ t) (Sum.inl i) (Sum.inr a₂) * M (Sum.inr a₂) (Sum.inl j) =
                0 := Finset.sum_eq_zero fun a₂ _ ↦ by
              have h0 : M (Sum.inr a₂) (Sum.inl j) = 0 := by rw [hblk]; simp
              rw [h0, mul_zero]
            rw [hz, add_zero]
            rfl
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.one_mul, ← hpow m]
        rfl
    have hOp : ∀ (q : F[X]) (u : Fin e → K),
        (Polynomial.aeval (conjBlockOp (F := F) uB.1 (algebraMap F K γ • Binvᵀ)) q (u, 0)).1 =
          Polynomial.aeval uB.1 q *ᵥ u := by
      intro q u
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        rw [map_add, LinearMap.add_apply, map_add, Matrix.add_mulVec, ← ih₁, ← ih₂]; rfl
      | monomial m c =>
        have hpow : ∀ t : ℕ,
            ((conjBlockOp (F := F) uB.1 (algebraMap F K γ • Binvᵀ) ^ t) (u, 0)).1 = uB.1 ^ t *ᵥ u :=
          fun t ↦ by
            induction t with
            | zero => simp
            | succ t iht =>
              rw [pow_succ', pow_succ', mul_apply_eq_comp, ← Matrix.mulVec_mulVec]
              change uB.1 *ᵥ
                ((conjBlockOp (F := F) uB.1 (algebraMap F K γ • Binvᵀ) ^ t) (u, 0)).1 = _
              rw [iht]
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
          Algebra.algebraMap_eq_smul_one (A := W →ₗ[F] W),
          Algebra.algebraMap_eq_smul_one (A := _root_.Matrix (Fin e) (Fin e) K),
          smul_mul_assoc, one_mul, Matrix.smul_mul, Matrix.one_mul, LinearMap.smul_apply]
        change c • ((conjBlockOp (F := F) uB.1 (algebraMap F K γ • Binvᵀ) ^ m) (u, 0)).1 =
          (c • uB.1 ^ m) *ᵥ u
        rw [hpow, Matrix.smul_mulVec]
    have hM1_vec : ∀ x : Fin r → F, Polynomial.aeval M₁ (p ^ k₁) *ᵥ x = 0 := by
      intro x
      let x' : Fin r ⊕ Fin r → F := Sum.elim x 0
      have hx' : (Polynomial.aeval M (p ^ k₁) *ᵥ x') ∘ Sum.inl =
          Polynomial.aeval M₁ (p ^ k₁) *ᵥ x := by
        ext i
        rw [← hM_pow (p ^ k₁)]
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x',
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
          Matrix.toBlocks₁₁, Matrix.of_apply]
      rw [← hx']
      have hlin : Polynomial.aeval M (p ^ k₁) *ᵥ x' =
          bW.repr (Polynomial.aeval (conjBlockOp (F := F) uB.1 (algebraMap F K γ • Binvᵀ)) (p ^ k₁)
            (bW.repr.symm (Finsupp.equivFunOnFinite.symm x'))) := by
        have hae : Polynomial.aeval M (p ^ k₁) =
            LinearMap.toMatrix bW bW
              (Polynomial.aeval (conjBlockOp (F := F) uB.1 (algebraMap F K γ • Binvᵀ)) (p ^ k₁)) :=
          Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv bW).toAlgHom
            (conjBlockOp (F := F) uB.1 (algebraMap F K γ • Binvᵀ)) (p ^ k₁)
        have hx'_eq : x' = ⇑(bW.repr (bW.repr.symm (Finsupp.equivFunOnFinite.symm x'))) := by
          ext i; simp
        conv_lhs => rw [hae, hx'_eq]
        exact LinearMap.toMatrix_mulVec_repr bW bW
          (Polynomial.aeval (conjBlockOp (F := F) uB.1 (algebraMap F K γ • Binvᵀ)) (p ^ k₁))
          (bW.repr.symm (Finsupp.equivFunOnFinite.symm x'))
      have hsnd0 : (bW.repr.symm (Finsupp.equivFunOnFinite.symm x')).2 = 0 :=
        hbW_symm_zero_inr x' fun j ↦ rfl
      ext i
      rw [Function.comp_apply, hlin]
      set w0 := bW.repr.symm (Finsupp.equivFunOnFinite.symm x')
      have hw0 : w0 = (w0.1, 0) := Prod.ext rfl hsnd0
      have h1 : (Polynomial.aeval (conjBlockOp (F := F) uB.1 (algebraMap F K γ • Binvᵀ))
          (p ^ k₁) w0).1 = 0 := by
        rw [hw0, hOp (p ^ k₁) w0.1, map_pow, hk₁, Matrix.zero_mulVec]
      exact hbW_inl _ i h1
    ext i j
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hM1_vec (Pi.single j 1)) i
  have hM1_char : M₁.charpoly = p ^ e :=
    charpoly_eq_pow_of_aeval_pow_eq_zero hmon hirr hM1_p (by simp [r, d])
  have hM2_eq : M₂ᵀ * M₁ = γ • 1 := by
    have hg : Mᵀ * _root_.Matrix.J (Fin r) F * M = γ • _root_.Matrix.J (Fin r) F :=
      isGSpMatrix_iff.mp hgsp
    rw [hblk, Matrix.fromBlocks_transpose, Matrix.J, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply] at hg
    ext i j
    have hij := congrFun (congrFun (congrArg Matrix.toBlocks₂₁ hg) i) j
    simpa [Matrix.toBlocks₂₁] using hij
  have hM1_unit : IsUnit M₁ := by
    have hdet : (γ⁻¹ • M₂ᵀ).det * M₁.det = 1 := by
      rw [← Matrix.det_mul, Matrix.smul_mul, hM2_eq, smul_smul, inv_mul_cancel₀ hγ, one_smul,
        Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det M₁).mpr
      (isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hdet⟩)
  obtain ⟨uM1, huM1⟩ := hM1_unit
  have hM2_symp : M₂ᵀ = γ • (uM1⁻¹).1 := by
    calc M₂ᵀ = (M₂ᵀ * uM1.1) * (uM1⁻¹).1 := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = (γ • 1) * (uM1⁻¹).1 := by rw [huM1, hM2_eq]
      _ = γ • (uM1⁻¹).1 := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hM2_pdual : Polynomial.aeval M₂ (gammaDual γ p ^ k₁) = 0 := by
    have hT : Polynomial.aeval M₂ᵀ (gammaDual γ p ^ k₁) = 0 := by
      rw [map_pow, hM2_symp, aeval_smul_inv_gammaDual]
      have huM1_p : Polynomial.aeval uM1.1 p ^ k₁ = 0 := by rw [← map_pow, huM1, hM1_p]
      have hu_comm : Commute (uM1⁻¹).1 uM1.1 := by
        change (uM1⁻¹).1 * uM1.1 = uM1.1 * (uM1⁻¹).1
        rw [Units.inv_mul, Units.mul_inv]
      have hcomm := (commute_aeval_right hu_comm p).pow_left p.natDegree
      rw [smul_pow, smul_pow, hcomm.mul_pow, huM1_p, mul_zero, smul_zero, smul_zero]
    have htrans : ∀ q : F[X], Polynomial.aeval M₂ᵀ q = (Polynomial.aeval M₂ q)ᵀ := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, Matrix.transpose_add, ih₁, ih₂]
      | monomial j c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul,
          Matrix.transpose_pow]
    rw [htrans] at hT
    exact Matrix.transpose_eq_zero.mp hT
  have hM2_char : M₂.charpoly = gammaDual γ p ^ e :=
    charpoly_eq_pow_of_aeval_pow_eq_zero (gammaDual_monic γ hp0)
      (gammaDual_irreducible hγ hmon hp0 hirr) hM2_pdual
      (by rw [gammaDual_natDegree γ hp0]; simp [r, d])
  change M.charpoly = (p * gammaDual γ p) ^ e
  rw [hblk, Matrix.charpoly_fromBlocks_zero₁₂, hM1_char, hM2_char, ← mul_pow]

private theorem conjPair_orbit_unique {F : Type*} [Field F]
    {γ : F} {p : F[X]} [Fact (Irreducible p)]
    [FiniteDimensional F (AdjoinRoot p)] [Algebra.IsSeparable F (AdjoinRoot p)] (e : ℕ)
    (bW : Module.Basis (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e)) F
      ((Fin e → AdjoinRoot p) × (Fin e → AdjoinRoot p)))
    (hωW_eq : ∀ x y : (Fin e → AdjoinRoot p) × (Fin e → AdjoinRoot p),
      stdSympForm (p.natDegree * e) F (bW.repr x) (bW.repr y) =
        ∑ t : Fin e, Algebra.trace F (AdjoinRoot p) (x.2 t * y.1 t - x.1 t * y.2 t))
    (hcop_pp : IsCoprime p (gammaDual γ p))
    (hsep_pp : IsCoprime (p * gammaDual γ p) (Polynomial.derivative (p * gammaDual γ p)))
    (hdual_ann : Polynomial.aeval (algebraMap F (AdjoinRoot p) γ * (AdjoinRoot.root p)⁻¹)
      (gammaDual γ p) = 0)
    (hB_unit : ∀ N : {N : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p) // IsNilpotent N},
      IsUnit (AdjoinRoot.root p • (1 : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p)) + N.1))
    (M0 : {N : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p) // IsNilpotent N} →
      _root_.Matrix (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e))
        (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e)) F)
    (hM0_def : ∀ N, M0 N = LinearMap.toMatrix bW bW
      (conjBlockOp (F := F) (hB_unit N).unit.1
        (algebraMap F (AdjoinRoot p) γ • ((hB_unit N).unit⁻¹).1ᵀ)))
    (hM0_char : ∀ N, (M0 N).charpoly = (p * gammaDual γ p) ^ e)
    (S0 : _root_.Matrix (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e))
      (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e)) F)
    (hS0_eq : S0 = LinearMap.toMatrix bW bW
      (conjBlockOp (F := F) (AdjoinRoot.root p • 1)
        ((algebraMap F (AdjoinRoot p) γ * (AdjoinRoot.root p)⁻¹) • 1)))
    (hS0_op_poly : ∀ (q : F[X]) (u v : Fin e → AdjoinRoot p),
      Polynomial.aeval (conjBlockOp (F := F) (AdjoinRoot.root p • 1)
        ((algebraMap F (AdjoinRoot p) γ * (AdjoinRoot.root p)⁻¹) • 1)) q (u, v) =
        (Polynomial.aeval (AdjoinRoot.root p) q • u,
         Polynomial.aeval (algebraMap F (AdjoinRoot p) γ * (AdjoinRoot.root p)⁻¹) q • v))
    (hS0_spec : ∀ N, Commute (M0 N) S0 ∧ Polynomial.aeval S0 (p * gammaDual γ p) = 0 ∧
      IsNilpotent (M0 N - S0))
    {g₁ g₂ : symplecticGroup (Fin (p.natDegree * e)) F}
    {N₁ N₂ : {N : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p) // IsNilpotent N}}
    (hmat : g₁.1 * M0 N₁ * (g₁⁻¹).1 = g₂.1 * M0 N₂ * (g₂⁻¹).1) :
    ∃ C : GL (Fin e) (AdjoinRoot p),
      g₂.1 = g₁.1 * LinearMap.toMatrix bW bW
        (conjBlockOp (F := F) C.1 (C⁻¹ : GL (Fin e) (AdjoinRoot p)).1ᵀ) ∧
      N₂.1 = (C⁻¹ : GL (Fin e) (AdjoinRoot p)).1 * N₁.1 * C.1 := by
  let d : ℕ := p.natDegree
  let r : ℕ := d * e
  let K := AdjoinRoot p
  let α : K := AdjoinRoot.root p
  let W := (Fin e → K) × (Fin e → K)
  let G := symplecticGroup (Fin r) F
  let blockOp : _root_.Matrix (Fin e) (Fin e) K → _root_.Matrix (Fin e) (Fin e) K → (W →ₗ[F] W) :=
    conjBlockOp
  have hα_p : Polynomial.aeval α p = 0 := by
    rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root p
  let k : G := g₁⁻¹ * g₂
  have hk_comm : k.1 * M0 N₂ = M0 N₁ * k.1 := by
    have hk1 : (k.1 : _root_.Matrix _ _ F) = (g₁⁻¹).1 * g₂.1 := rfl
    have h1 : (g₁⁻¹).1 * g₁.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel g₁)
    have h2 : (g₂⁻¹).1 * g₂.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel g₂)
    calc k.1 * M0 N₂
        = (g₁⁻¹).1 * (g₂.1 * M0 N₂ * (g₂⁻¹).1) * g₂.1 := by
          rw [hk1]
          calc (g₁⁻¹).1 * g₂.1 * M0 N₂
              = (g₁⁻¹).1 * g₂.1 * M0 N₂ * ((g₂⁻¹).1 * g₂.1) := by rw [h2, Matrix.mul_one]
            _ = (g₁⁻¹).1 * (g₂.1 * M0 N₂ * (g₂⁻¹).1) * g₂.1 := by simp only [Matrix.mul_assoc]
      _ = (g₁⁻¹).1 * (g₁.1 * M0 N₁ * (g₁⁻¹).1) * g₂.1 := by rw [hmat]
      _ = M0 N₁ * k.1 := by
          rw [hk1]
          calc (g₁⁻¹).1 * (g₁.1 * M0 N₁ * (g₁⁻¹).1) * g₂.1
              = ((g₁⁻¹).1 * g₁.1) * M0 N₁ * ((g₁⁻¹).1 * g₂.1) := by simp only [Matrix.mul_assoc]
            _ = M0 N₁ * ((g₁⁻¹).1 * g₂.1) := by rw [h1, Matrix.one_mul]
  have hk_S0 : k.1 * S0 = S0 * k.1 := by
    let uk : (_root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)ˣ :=
      ⟨k.1, (k⁻¹).1, congrArg (fun x : G ↦ x.1) (mul_inv_cancel k),
        congrArg (fun x : G ↦ x.1) (inv_mul_cancel k)⟩
    have hki : (k⁻¹).1 * k.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel k)
    have hki' : k.1 * (k⁻¹).1 = 1 := congrArg (fun x : G ↦ x.1) (mul_inv_cancel k)
    let S' := uk.1 * S0 * (uk⁻¹ : _).1
    have hk_inv : M0 N₂ * (k⁻¹).1 = (k⁻¹).1 * M0 N₁ := by
      calc M0 N₂ * (k⁻¹).1 = ((k⁻¹).1 * k.1) * M0 N₂ * (k⁻¹).1 := by rw [hki, Matrix.one_mul]
        _ = (k⁻¹).1 * (M0 N₁ * k.1) * (k⁻¹).1 := by rw [← hk_comm]; simp only [Matrix.mul_assoc]
        _ = (k⁻¹).1 * M0 N₁ := by simp only [Matrix.mul_assoc, hki', Matrix.mul_one]
    have hcomm1 : Commute (M0 N₁) S' := by
      change M0 N₁ * (k.1 * S0 * (k⁻¹).1) = (k.1 * S0 * (k⁻¹).1) * M0 N₁
      calc M0 N₁ * (k.1 * S0 * (k⁻¹).1)
          = (M0 N₁ * k.1) * S0 * (k⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = k.1 * (M0 N₂ * S0) * (k⁻¹).1 := by rw [← hk_comm]; simp only [Matrix.mul_assoc]
        _ = k.1 * (S0 * M0 N₂) * (k⁻¹).1 := by rw [(hS0_spec N₂).1.eq]
        _ = k.1 * S0 * (M0 N₂ * (k⁻¹).1) := by simp only [Matrix.mul_assoc]
        _ = (k.1 * S0 * (k⁻¹).1) * M0 N₁ := by rw [hk_inv]; simp only [Matrix.mul_assoc]
    obtain ⟨Q, hQ1, hQnil, _⟩ := exists_semisimple_nilpotent_decomp hsep_pp
      (by rw [← hM0_char N₁]; exact Matrix.aeval_self_charpoly (M0 N₁))
    have hS0_eq_Q : S0 = Polynomial.aeval (M0 N₁) Q := by
      have hcomm_SQ : Commute S0 (Polynomial.aeval (M0 N₁) Q) :=
        commute_aeval_right (hS0_spec N₁).1.symm Q
      have hnil_diff : IsNilpotent (S0 - Polynomial.aeval (M0 N₁) Q) := by
        have : S0 - Polynomial.aeval (M0 N₁) Q =
            (M0 N₁ - Polynomial.aeval (M0 N₁) Q) - (M0 N₁ - S0) := by abel
        rw [this]
        have hcomm_MN := commute_aeval_right (Commute.refl (M0 N₁)) Q
        exact ((Commute.refl _).sub_right (hS0_spec N₁).1).sub_left
          (hcomm_MN.symm.sub_right hcomm_SQ.symm) |>.isNilpotent_sub hQnil (hS0_spec N₁).2.2
      exact eq_of_aeval_eq_zero_of_commute_of_isNilpotent_sub hsep_pp hcomm_SQ
        (hS0_spec N₁).2.1 hQ1 hnil_diff
    have hcomm_SS' : Commute S0 S' := by rw [hS0_eq_Q]; exact commute_aeval_left hcomm1 Q
    have hS'_ann : Polynomial.aeval S' (p * gammaDual γ p) = 0 := by
      rw [aeval_unit_conj uk S0, (hS0_spec N₁).2.1, Matrix.mul_zero, Matrix.zero_mul]
    have hdiff_S' : IsNilpotent (M0 N₁ - S') := by
      have hsub : M0 N₁ - S' = uk.1 * (M0 N₂ - S0) * (uk⁻¹ : _).1 := by
        change M0 N₁ - k.1 * S0 * (k⁻¹).1 = k.1 * (M0 N₂ - S0) * (k⁻¹).1
        rw [Matrix.mul_sub, Matrix.sub_mul, hk_comm]
        simp only [Matrix.mul_assoc, hki', Matrix.mul_one]
      rw [hsub]; exact isNilpotent_unit_conj uk (hS0_spec N₂).2.2
    have hSS'_nil : IsNilpotent (S0 - S') := by
      have : S0 - S' = (M0 N₁ - S') - (M0 N₁ - S0) := by abel
      rw [this]
      exact ((Commute.refl _).sub_right (hS0_spec N₁).1).sub_left
        (hcomm1.symm.sub_right hcomm_SS'.symm) |>.isNilpotent_sub hdiff_S' (hS0_spec N₁).2.2
    have hS_eq : S0 = S' :=
      eq_of_aeval_eq_zero_of_commute_of_isNilpotent_sub hsep_pp hcomm_SS'
        (hS0_spec N₁).2.1 hS'_ann hSS'_nil
    calc k.1 * S0 = S' * k.1 := by
          change k.1 * S0 = k.1 * S0 * (k⁻¹).1 * k.1
          simp only [Matrix.mul_assoc, hki, Matrix.mul_one]
      _ = S0 * k.1 := by rw [← hS_eq]
  let fk : W →ₗ[F] W := (LinearMap.toMatrix bW bW).symm k.1
  have hfk_S0 : Commute fk (blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1)) := by
    change fk.comp (blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1)) =
      (blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1)).comp fk
    apply (LinearMap.toMatrix bW bW).injective
    rw [LinearMap.toMatrix_comp bW bW bW, LinearMap.toMatrix_comp bW bW bW,
      LinearEquiv.apply_symm_apply, ← hS0_eq, hk_S0]
  have hfk_poly : ∀ (q : F[X]) (u v : Fin e → K),
      fk (Polynomial.aeval α q • u, Polynomial.aeval (algebraMap F K γ * α⁻¹) q • v) =
        (Polynomial.aeval α q • (fk (u, v)).1,
         Polynomial.aeval (algebraMap F K γ * α⁻¹) q • (fk (u, v)).2) := by
    intro q u v
    have hcomm_q := (commute_aeval_right hfk_S0 q).eq
    have h1 := LinearMap.congr_fun hcomm_q (u, v)
    change fk (Polynomial.aeval (blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1)) q (u, v)) =
      Polynomial.aeval (blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1)) q (fk (u, v)) at h1
    rw [hS0_op_poly, ← Prod.eta (fk (u, v)), hS0_op_poly] at h1
    exact h1
  obtain ⟨u_bez, v_bez, huv_bez⟩ := hcop_pp
  have hv_α : Polynomial.aeval α (v_bez * gammaDual γ p) = 1 := by
    simpa [map_add, map_mul, hα_p] using congrArg (Polynomial.aeval α) huv_bez
  have hv_dual : Polynomial.aeval (algebraMap F K γ * α⁻¹) (v_bez * gammaDual γ p) = 0 := by
    rw [map_mul, hdual_ann, mul_zero]
  have hfk_fst : ∀ u : Fin e → K, (fk (u, 0)).2 = 0 := fun u ↦ by
    simpa [hv_α, hv_dual] using congrArg Prod.snd (hfk_poly (v_bez * gammaDual γ p) u 0)
  have hfk_snd : ∀ v : Fin e → K, (fk (0, v)).1 = 0 := fun v ↦ by
    have h0 := congrArg Prod.fst (hfk_poly (v_bez * gammaDual γ p) 0 v)
    rw [hv_α, hv_dual, one_smul, zero_smul,
      show (0, 0) = (0 : W) from rfl, map_zero] at h0
    dsimp only at h0
    rw [one_smul] at h0
    exact h0.symm
  have hfk_Klin : ∀ (c : K) (u : Fin e → K), (fk (c • u, 0)).1 = c • (fk (u, 0)).1 := by
    intro c u
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective c
    rw [← AdjoinRoot.aeval_eq q]
    simpa only [smul_zero] using congrArg Prod.fst (hfk_poly q u 0)
  let fC : (Fin e → K) →ₗ[K] (Fin e → K) :=
    { toFun := fun u ↦ (fk (u, 0)).1
      map_add' := fun u₁ u₂ ↦ by
        have h := congrArg Prod.fst (fk.map_add (u₁, 0) (u₂, 0))
        have hadd : (u₁, (0 : Fin e → K)) + (u₂, 0) = (u₁ + u₂, 0) :=
          Prod.ext rfl (add_zero 0)
        rwa [hadd] at h
      map_smul' := hfk_Klin }
  let Cmat : _root_.Matrix (Fin e) (Fin e) K := LinearMap.toMatrix' fC
  have hCmat_apply : ∀ u : Fin e → K, Cmat *ᵥ u = (fk (u, 0)).1 := LinearMap.toMatrix'_mulVec fC
  let fki : W →ₗ[F] W := (LinearMap.toMatrix bW bW).symm (k⁻¹).1
  have hfk_comp_fki : fk.comp fki = LinearMap.id ∧ fki.comp fk = LinearMap.id := by
    have h1 : k.1 * (k⁻¹).1 = 1 := congrArg (fun x : G ↦ x.1) (mul_inv_cancel k)
    have h2 : (k⁻¹).1 * k.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel k)
    constructor <;> apply (LinearMap.toMatrix bW bW).injective <;>
      simp [fk, fki, LinearMap.toMatrix_comp bW bW bW, h1, h2]
  have hC_inj : Function.Injective fC := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : fk (u, 0) = 0 := Prod.ext hu (hfk_fst u)
    have h1 : (fki (fk (u, 0))).1 = 0 := by rw [h0, map_zero]; rfl
    have h2 : (fki (fk (u, 0))).1 = u :=
      congrArg Prod.fst (LinearMap.congr_fun hfk_comp_fki.2 (u, 0))
    exact h2.symm.trans h1
  have hC_unit : IsUnit Cmat := by
    have hsurj := (LinearMap.injective_iff_surjective (f := fC)).mp hC_inj
    let eC := LinearEquiv.ofBijective fC ⟨hC_inj, hsurj⟩
    have hLR : fC.comp eC.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ eC.apply_symm_apply x
    have hRL : eC.symm.toLinearMap.comp fC = LinearMap.id :=
      LinearMap.ext fun x ↦ eC.symm_apply_apply x
    refine ⟨⟨Cmat, LinearMap.toMatrix' eC.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix'_comp, hLR, LinearMap.toMatrix'_id]
    · rw [← LinearMap.toMatrix'_comp, hRL, LinearMap.toMatrix'_id]
  let C : GL (Fin e) K := hC_unit.unit
  have hC1 : C.1 = Cmat := hC_unit.unit_spec
  have hfk_eq : fk = blockOp C.1 ((C⁻¹ : GL (Fin e) K).1ᵀ) := by
    have hω_fk : ∀ x y : W,
        ∑ t : Fin e, Algebra.trace F K ((fk x).2 t * (fk y).1 t - (fk x).1 t * (fk y).2 t) =
          ∑ t : Fin e, Algebra.trace F K (x.2 t * y.1 t - x.1 t * y.2 t) := by
      intro x y
      rw [← hωW_eq, ← hωW_eq]
      have hrepr : ∀ z : W, bW.repr (fk z) = k.1 *ᵥ bW.repr z := fun z ↦ by
        simpa [fk] using (LinearMap.toMatrix_mulVec_repr bW bW fk z).symm
      rw [hrepr x, hrepr y]
      have hk1 : IsGSpMatrix r 1 k.1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr k.2
      rw [stdSympForm_gsp hk1, one_mul]
    have hfk_v : ∀ v : Fin e → K, (fk (0, v)).2 = (C⁻¹ : GL (Fin e) K).1ᵀ *ᵥ v := by
      intro v
      have hmul : C.1ᵀ *ᵥ (fk (0, v)).2 = v := by
        ext s
        apply sub_eq_zero.mp
        have htrs : ∀ c : K, Algebra.trace F K (c * (C.1ᵀ *ᵥ (fk (0, v)).2 - v) s) = 0 := by
          intro c
          let u : Fin e → K := Pi.single s c
          have h := hω_fk (0, v) (u, 0)
          simp only [hfk_snd v, hfk_fst u, Pi.zero_apply, mul_zero, sub_zero,
            ← hCmat_apply u, ← hC1] at h
          have hdot1 : ∑ i : Fin e, (fk (0, v)).2 i * (C.1 *ᵥ u) i =
              (C.1ᵀ *ᵥ (fk (0, v)).2) s * c := by
            have : ∑ i, (fk (0, v)).2 i * (C.1 *ᵥ u) i =
                dotProduct (fk (0, v)).2 (C.1 *ᵥ u) := rfl
            rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            simp [dotProduct, u, Pi.single_apply, mul_comm]
          have hdot2 : ∑ i : Fin e, v i * u i = v s * c := by simp [u, Pi.single_apply]
          rw [← map_sum, ← map_sum, hdot1, hdot2] at h
          rw [Pi.sub_apply, mul_sub, map_sub, mul_comm c, mul_comm c, h, sub_self]
        have hmem : (C.1ᵀ *ᵥ (fk (0, v)).2 - v) s ∈ LinearMap.ker (Algebra.traceForm F K) :=
          LinearMap.mem_ker.mpr (LinearMap.ext fun c ↦ by
            rw [Algebra.traceForm_apply, mul_comm]; exact htrs c)
        rw [(traceForm_nondegenerate F K).ker_eq_bot] at hmem
        exact hmem
      have hinv := congrArg (((C⁻¹ : GL (Fin e) K).1ᵀ) *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
        Matrix.one_mulVec] at hinv
      exact hinv
    refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_
    · have hsplit : (u, v) = (u, 0) + (0, v) := Prod.ext (add_zero u).symm (zero_add v).symm
      change (fk (u, v)).1 = C.1 *ᵥ u
      rw [hsplit, map_add, Prod.fst_add, hfk_snd, add_zero, hC1, hCmat_apply]
    · have hsplit : (u, v) = (u, 0) + (0, v) := Prod.ext (add_zero u).symm (zero_add v).symm
      change (fk (u, v)).2 = (C⁻¹ : GL (Fin e) K).1ᵀ *ᵥ v
      rw [hsplit, map_add, Prod.snd_add, hfk_fst, zero_add, hfk_v]
  have hk_mat : LinearMap.toMatrix bW bW (blockOp C.1 (C⁻¹ : GL (Fin e) K).1ᵀ) = k.1 := by
    rw [← hfk_eq]; exact (LinearMap.toMatrix bW bW).apply_symm_apply k.1
  have hcomp : fk.comp (blockOp (hB_unit N₂).unit.1
        (algebraMap F K γ • ((hB_unit N₂).unit⁻¹ : _).1ᵀ)) =
      (blockOp (hB_unit N₁).unit.1
        (algebraMap F K γ • ((hB_unit N₁).unit⁻¹ : _).1ᵀ)).comp fk := by
    apply (LinearMap.toMatrix bW bW).injective
    rw [LinearMap.toMatrix_comp bW bW bW, LinearMap.toMatrix_comp bW bW bW,
      LinearEquiv.apply_symm_apply, ← hM0_def N₂, ← hM0_def N₁]
    exact hk_comm
  have hC_N : C.1 * N₂.1 = N₁.1 * C.1 := by
    ext i j
    have hv := congrArg (fun f : W →ₗ[F] W ↦ (f (Pi.single j 1, 0)).1 i) hcomp
    rw [hfk_eq] at hv
    have hu1 : (hB_unit N₁).unit.1 = α • 1 + N₁.1 := (hB_unit N₁).unit_spec
    have hu2 : (hB_unit N₂).unit.1 = α • 1 + N₂.1 := (hB_unit N₂).unit_spec
    simp only [LinearMap.comp_apply, blockOp, conjBlockOp, LinearMap.coe_mk, AddHom.coe_mk,
      hu1, hu2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pi.add_apply] at hv
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using add_left_cancel hv
  refine ⟨C, ?_, ?_⟩
  · rw [hk_mat]
    exact (congrArg (fun x : G ↦ x.1) (mul_inv_cancel_left g₁ g₂)).symm
  · calc N₂.1 = ((C⁻¹ : GL (Fin e) K).1 * C.1) * N₂.1 := by rw [Units.inv_mul, Matrix.one_mul]
      _ = (C⁻¹ : GL (Fin e) K).1 * (C.1 * N₂.1) := by rw [Matrix.mul_assoc]
      _ = (C⁻¹ : GL (Fin e) K).1 * N₁.1 * C.1 := by rw [hC_N, Matrix.mul_assoc]

private theorem conjPair_semisimple_spec {F : Type*} [Field F]
    {γ : F} {p : F[X]} [Fact (Irreducible p)] (e : ℕ)
    (bW : Module.Basis (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e)) F
      ((Fin e → AdjoinRoot p) × (Fin e → AdjoinRoot p)))
    (hα_p : Polynomial.aeval (AdjoinRoot.root p) p = 0)
    (hα_ne : AdjoinRoot.root p ≠ 0)
    (hdual_ann : Polynomial.aeval
      (algebraMap F (AdjoinRoot p) γ * (AdjoinRoot.root p)⁻¹) (gammaDual γ p) = 0)
    (hB_unit : ∀ N : {N : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p) // IsNilpotent N},
      IsUnit (AdjoinRoot.root p • (1 : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p)) + N.1))
    (S0 : _root_.Matrix (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e))
      (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e)) F)
    (hS0_eq : S0 = LinearMap.toMatrix bW bW
      (conjBlockOp (AdjoinRoot.root p • 1)
        ((algebraMap F (AdjoinRoot p) γ * (AdjoinRoot.root p)⁻¹) • 1)))
    (hS0_op_poly : ∀ (q : F[X]) (u v : Fin e → AdjoinRoot p),
      Polynomial.aeval (conjBlockOp (F := F) (AdjoinRoot.root p • 1)
        ((algebraMap F (AdjoinRoot p) γ * (AdjoinRoot.root p)⁻¹) • 1)) q (u, v) =
        (Polynomial.aeval (AdjoinRoot.root p) q • u,
         Polynomial.aeval (algebraMap F (AdjoinRoot p) γ * (AdjoinRoot.root p)⁻¹) q • v))
    (N : {N : _root_.Matrix (Fin e) (Fin e) (AdjoinRoot p) // IsNilpotent N}) :
    let uB := (hB_unit N).unit
    let M0N := LinearMap.toMatrix bW bW
      (conjBlockOp uB.1 (algebraMap F (AdjoinRoot p) γ • (uB⁻¹).1ᵀ))
    Commute M0N S0 ∧ Polynomial.aeval S0 (p * gammaDual γ p) = 0 ∧
      IsNilpotent (M0N - S0) := by
  let K := AdjoinRoot p
  let α : K := AdjoinRoot.root p
  let blockOp : _root_.Matrix (Fin e) (Fin e) K → _root_.Matrix (Fin e) (Fin e) K →
      (((Fin e → K) × (Fin e → K)) →ₗ[F] ((Fin e → K) × (Fin e → K))) := conjBlockOp
  set uB := (hB_unit N).unit
  set Binv : _root_.Matrix (Fin e) (Fin e) K := (uB⁻¹).1
  set M0N := LinearMap.toMatrix bW bW (blockOp uB.1 (algebraMap F K γ • Binvᵀ))
  have huB : uB.1 = α • 1 + N.1 := (hB_unit N).unit_spec
  have hcomm : Commute M0N S0 := by
    change M0N * S0 = S0 * M0N
    rw [hS0_eq]
    dsimp only [M0N]
    rw [← LinearMap.toMatrix_comp bW bW bW, ← LinearMap.toMatrix_comp bW bW bW]
    apply congrArg (LinearMap.toMatrix bW bW)
    refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_
    · simp only [LinearMap.comp_apply, blockOp, conjBlockOp, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · simp only [LinearMap.comp_apply, blockOp, conjBlockOp, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      rw [smul_comm]
  have hS0_ann : Polynomial.aeval S0 (p * gammaDual γ p) = 0 := by
    rw [hS0_eq]
    change Polynomial.aeval ((LinearMap.toMatrixAlgEquiv bW).toAlgHom
      (blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1))) (p * gammaDual γ p) = 0
    rw [Polynomial.aeval_algHom_apply]
    have hop : Polynomial.aeval (blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1))
        (p * gammaDual γ p) = 0 := by
      refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_
      · rw [hS0_op_poly]; dsimp only; rw [map_mul, hα_p, zero_mul, zero_smul]; rfl
      · rw [hS0_op_poly]; dsimp only; rw [map_mul, hdual_ann, mul_zero, zero_smul]; rfl
    rw [hop, map_zero]
  have hdiff_nil : IsNilpotent (M0N - S0) := by
    have hsub_op : blockOp uB.1 (algebraMap F K γ • Binvᵀ) -
        blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1) =
        blockOp N.1 (algebraMap F K γ • (Binv - α⁻¹ • 1)ᵀ) := by
      refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_
      · simp [blockOp, conjBlockOp, huB, Matrix.add_mulVec, Matrix.smul_mulVec]
      · simp [blockOp, conjBlockOp, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.sub_mulVec, Matrix.smul_mulVec, smul_sub, smul_smul]
    rw [hS0_eq]
    dsimp only [M0N]
    rw [← map_sub, hsub_op]
    have hBinv_nil : IsNilpotent (Binv - α⁻¹ • 1) := by
      have h1 : Binv - α⁻¹ • 1 = -(α⁻¹ • (Binv * N.1)) := by
        have h2 : Binv * (α • 1 + N.1) = 1 := by rw [← huB]; exact Units.inv_mul uB
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h2
        have h3 : Binv * N.1 = 1 - α • Binv := eq_sub_of_add_eq' h2
        rw [h3, smul_sub, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]; abel
      rw [h1]
      have hcomm_BN : Commute Binv N.1 := by
        have hcomm_uBN : Commute uB.1 N.1 := by
          rw [huB]
          refine Commute.add_left ?_ (Commute.refl N.1)
          change (α • (1 : _root_.Matrix (Fin e) (Fin e) K)) * N.1 =
            N.1 * (α • (1 : _root_.Matrix (Fin e) (Fin e) K))
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
        change Binv * N.1 = N.1 * Binv
        calc Binv * N.1 = Binv * N.1 * (uB.1 * Binv) := by rw [Units.mul_inv, Matrix.mul_one]
          _ = Binv * (uB.1 * N.1) * Binv := by
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc N.1, ← hcomm_uBN.eq, ← Matrix.mul_assoc]
          _ = N.1 * Binv := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      obtain ⟨k, hk⟩ := hcomm_BN.isNilpotent_mul_left N.2
      exact ⟨k, by rw [neg_pow, smul_pow, hk, smul_zero, mul_zero]⟩
    obtain ⟨k₁, hk₁⟩ := N.2
    obtain ⟨k₂, hk₂⟩ := hBinv_nil
    refine ⟨max k₁ k₂, ?_⟩
    change (LinearMap.toMatrixAlgEquiv bW
      (blockOp N.1 (algebraMap F K γ • (Binv - α⁻¹ • 1)ᵀ))) ^ max k₁ k₂ = 0
    rw [← map_pow]
    have hpow_op : ∀ t : ℕ, (blockOp N.1 (algebraMap F K γ • (Binv - α⁻¹ • 1)ᵀ)) ^ t =
        blockOp (N.1 ^ t) ((algebraMap F K γ • (Binv - α⁻¹ • 1)ᵀ) ^ t) := by
      intro t
      induction t with
      | zero =>
        refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_ <;> simp [blockOp, conjBlockOp]
      | succ t iht =>
        rw [pow_succ', pow_succ', pow_succ', iht]
        refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_ <;>
          simp [blockOp, conjBlockOp, Matrix.mulVec_mulVec]
    rw [hpow_op]
    have h1 : N.1 ^ max k₁ k₂ = 0 := by
      rw [← Nat.add_sub_of_le (le_max_left k₁ k₂), pow_add, hk₁, Matrix.zero_mul]
    have h2 : (algebraMap F K γ • (Binv - α⁻¹ • 1)ᵀ) ^ max k₁ k₂ = 0 := by
      have h2' : (Binv - α⁻¹ • 1) ^ max k₁ k₂ = 0 := by
        rw [← Nat.add_sub_of_le (le_max_right k₁ k₂), pow_add, hk₂, Matrix.zero_mul]
      rw [smul_pow, ← Matrix.transpose_pow, h2', Matrix.transpose_zero, smul_zero]
    rw [h1, h2]
    have hzero : blockOp (0 : _root_.Matrix (Fin e) (Fin e) K) 0 = 0 := by
      refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_ <;> simp [blockOp, conjBlockOp]
    rw [hzero, map_zero]
  exact ⟨hcomm, hS0_ann, hdiff_nil⟩

/-- **Type 1 primary bound**: if $p \in F[X]$ is monic irreducible of degree $d \ge 1$ with
$p(0) \ne 0$ and $p \ne \tilde{p} = \mathrm{gammaDual}\,\gamma\,p$, then for $r = de$,
$$(|F| - 1)^{de} \cdot \#\{A \in \mathrm{GSp}(2de, F)^\gamma \mid \chi_A = (p\tilde{p})^e\}
  \le \#\mathrm{Sp}(2de, F).$$ -/
theorem card_isGSpMatrix_charpoly_conjPair_pow_le {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : γ ≠ 0) {p : F[X]} (hmon : p.Monic) (hirr : Irreducible p)
    (hp0 : p.coeff 0 ≠ 0) (hne : p ≠ gammaDual γ p) (e : ℕ) :
    (Fintype.card F - 1) ^ (p.natDegree * e) *
        Nat.card {A : _root_.Matrix (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e))
            (Fin (p.natDegree * e) ⊕ Fin (p.natDegree * e)) F //
            IsGSpMatrix (p.natDegree * e) γ A ∧ A.charpoly = (p * gammaDual γ p) ^ e} ≤
      Nat.card (symplecticGroup (Fin (p.natDegree * e)) F) := by
  classical
  set d := p.natDegree
  set r := d * e
  have hd_pos : 1 ≤ d := hirr.natDegree_pos
  have : Fact (Irreducible p) := ⟨hirr⟩
  let K := AdjoinRoot p
  let α : K := AdjoinRoot.root p
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  let bK : Module.Basis (Fin d) F K := pb.basis
  have : FiniteDimensional F K := pb.finite
  have : Finite K := Module.finite_of_finite F
  have : Fintype K := Fintype.ofFinite K
  have hcard_K : Fintype.card K = Fintype.card F ^ d := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), Module.finrank_eq_card_basis bK,
      Fintype.card_fin]
  have hα_p : Polynomial.aeval α p = 0 := by
    rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root p
  have hα_ne : α ≠ 0 := by
    intro h0
    have := hα_p
    rw [Polynomial.aeval_def, h0, Polynomial.eval₂_at_zero] at this
    exact hp0 ((algebraMap F K).injective (this.trans (map_zero _).symm))
  have : Algebra.IsSeparable F K := inferInstance
  obtain ⟨bDual, hbDual⟩ := exists_traceDualBasis bK
  let idxE : Fin e × Fin d ≃ Fin r := finProdFinEquiv.trans (finCongr (mul_comm e d))
  let W := (Fin e → K) × (Fin e → K)
  let V := Fin r ⊕ Fin r → F
  let bW : Module.Basis (Fin r ⊕ Fin r) F W :=
    Module.Basis.ofEquivFun
      { toFun := fun x ↦ fun
          | Sum.inl k => bK.repr (x.1 (idxE.symm k).1) (idxE.symm k).2
          | Sum.inr k => bDual.repr (x.2 (idxE.symm k).1) (idxE.symm k).2
        invFun := fun f ↦
          (fun t ↦ bK.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ f (Sum.inl (idxE (t, i)))),
           fun t ↦
            bDual.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ f (Sum.inr (idxE (t, i)))))
        left_inv := fun ⟨u, v⟩ ↦ by
          apply Prod.ext <;> ext t
          · dsimp only
            have : (Finsupp.equivFunOnFinite.symm fun i ↦
                bK.repr (u (idxE.symm (idxE (t, i))).1) (idxE.symm (idxE (t, i))).2) =
                bK.repr (u t) := by ext i; simp
            rw [this, bK.repr.symm_apply_apply]
          · dsimp only
            have : (Finsupp.equivFunOnFinite.symm fun i ↦
                bDual.repr (v (idxE.symm (idxE (t, i))).1) (idxE.symm (idxE (t, i))).2) =
                bDual.repr (v t) := by ext i; simp
            rw [this, bDual.repr.symm_apply_apply]
        right_inv := fun f ↦ by ext (k | k) <;> simp
        map_add' := fun x₁ x₂ ↦ by ext (k | k) <;> dsimp only [W] <;> simp
        map_smul' := fun c x ↦ by ext (k | k) <;> dsimp only [W] <;> simp }
  have hωW_eq : ∀ x y : W,
      stdSympForm r F (bW.repr x) (bW.repr y) =
        ∑ t : Fin e, Algebra.trace F K (x.2 t * y.1 t - x.1 t * y.2 t) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    have hpair : ∀ (a b : K),
        Algebra.trace F K (a * b) = ∑ i : Fin d, bK.repr a i * bDual.repr b i := by
      intro a b
      conv_lhs => rw [← bK.sum_repr a, ← bDual.sum_repr b]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
        smul_eq_mul, hbDual]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hji; simp [hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hJ : stdSympForm r F (bW.repr (u₁, v₁)) (bW.repr (u₂, v₂)) =
        ∑ k : Fin r, (bW.repr (u₁, v₁) (Sum.inr k) * bW.repr (u₂, v₂) (Sum.inl k) -
          bW.repr (u₁, v₁) (Sum.inl k) * bW.repr (u₂, v₂) (Sum.inr k)) := by
      simp only [stdSympForm_apply, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.J,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
        zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_mul, ite_mul, one_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_neg, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib]
      ring
    rw [hJ, ← Equiv.sum_comp idxE, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_sub, mul_comm (v₁ t), hpair (u₂ t) (v₁ t), hpair (u₁ t) (v₂ t),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [bW, mul_comm]
  let NilpK := {N : _root_.Matrix (Fin e) (Fin e) K // IsNilpotent N}
  have hB_unit : ∀ N : NilpK, IsUnit (α • (1 : _root_.Matrix (Fin e) (Fin e) K) + N.1) := by
    intro N
    have h1 : α • (1 : _root_.Matrix (Fin e) (Fin e) K) + N.1 =
        α • (1 - (-(α⁻¹ • N.1))) := by
      rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
    rw [h1]
    have hnil' : IsNilpotent (-(α⁻¹ • N.1)) := by
      obtain ⟨k, hk⟩ := N.2
      exact ⟨k, by rw [neg_pow, smul_pow, hk, smul_zero, mul_zero]⟩
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_isNilpotent hnil'
    refine ⟨⟨α • u.1, α⁻¹ • ((u⁻¹ : _) : _root_.Matrix _ _ K), ?_, ?_⟩, by simp [hu]⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul,
        Units.mul_inv]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα_ne, one_smul,
        Units.inv_mul]
  let blockOp : _root_.Matrix (Fin e) (Fin e) K → _root_.Matrix (Fin e) (Fin e) K → (W →ₗ[F] W) :=
    conjBlockOp
  have hblockOp_gsp : ∀ (B₁ B₂ : _root_.Matrix (Fin e) (Fin e) K) (μ : F),
      B₂ᵀ * B₁ = algebraMap F K μ • 1 →
      IsGSpMatrix r μ (LinearMap.toMatrix bW bW (blockOp B₁ B₂)) := by
    intro B₁ B₂ μ hB12
    set M := LinearMap.toMatrix bW bW (blockOp B₁ B₂)
    have hM_mul : ∀ x : W, M *ᵥ bW.repr x = bW.repr (blockOp B₁ B₂ x) := fun x ↦
      LinearMap.toMatrix_mulVec_repr bW bW (blockOp B₁ B₂) x
    have hω_M : ∀ x y : W,
        stdSympForm r F (M *ᵥ bW.repr x) (M *ᵥ bW.repr y) =
          μ * stdSympForm r F (bW.repr x) (bW.repr y) := by
      intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
      rw [hM_mul, hM_mul, hωW_eq, hωW_eq, ← map_sum, ← map_sum, ← smul_eq_mul, ← map_smul]
      congr 1
      have hdot : ∀ (v u : Fin e → K),
          ∑ t : Fin e, (B₂ *ᵥ v) t * (B₁ *ᵥ u) t =
            algebraMap F K μ * ∑ t : Fin e, v t * u t := by
        intro v u
        have h1 : ∑ t, (B₂ *ᵥ v) t * (B₁ *ᵥ u) t = dotProduct (B₂ *ᵥ v) (B₁ *ᵥ u) := rfl
        rw [h1]
        conv_lhs => rw [← Matrix.transpose_transpose B₂, Matrix.mulVec_transpose]
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hB12, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        rfl
      dsimp only [blockOp, conjBlockOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hdot v₁ u₂]
      have hdot2 : ∑ t : Fin e, (B₁ *ᵥ u₁) t * (B₂ *ᵥ v₂) t =
          algebraMap F K μ * ∑ t : Fin e, u₁ t * v₂ t := by
        simpa [mul_comm] using hdot v₂ u₁
      rw [hdot2, ← mul_sub, Algebra.smul_def]
    ext i j
    have h := hω_M (bW i) (bW j)
    simp only [Module.Basis.repr_self, stdSympForm_apply] at h
    have hL : dotProduct (M *ᵥ Finsupp.single i (1 : F))
        (_root_.Matrix.J (Fin r) F *ᵥ (M *ᵥ Finsupp.single j 1)) =
        (Mᵀ * _root_.Matrix.J (Fin r) F * M) i j := by
      conv_lhs => rw [← Matrix.transpose_transpose M, Matrix.mulVec_transpose]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.transpose_transpose]
      simp [dotProduct, Matrix.mulVec, Finsupp.single_apply]
    have hR : μ * dotProduct (Finsupp.single i (1 : F))
        (_root_.Matrix.J (Fin r) F *ᵥ Finsupp.single j 1) =
        (μ • _root_.Matrix.J (Fin r) F) i j := by
      simp [dotProduct, Matrix.mulVec, Finsupp.single_apply]
    exact hL.symm.trans (h.trans hR)
  let M0 : NilpK → _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F := fun N ↦
    let uB := (hB_unit N).unit
    let Binv : _root_.Matrix (Fin e) (Fin e) K := (uB⁻¹).1
    LinearMap.toMatrix bW bW (blockOp uB.1 (algebraMap F K γ • Binvᵀ))
  have hM0_gsp : ∀ N : NilpK, IsGSpMatrix r γ (M0 N) := fun N ↦ by
    apply hblockOp_gsp
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Units.inv_mul]
  have hM0_char : ∀ N : NilpK, (M0 N).charpoly = (p * gammaDual γ p) ^ e := fun N ↦ by
    have hzeroF : (Finsupp.equivFunOnFinite.symm fun _ : Fin d ↦ (0 : F)) = 0 := by ext; simp
    exact charpoly_conjBlockOp_eq hγ hmon hirr hp0 e bW
      (fun x i hx ↦ by simp [bW, hx])
      (fun x i hx ↦ by simp [bW, hx])
      (fun i ↦ by ext t; simp [bW, hzeroF])
      (fun j ↦ by ext t; simp [bW, hzeroF])
      (fun x' hx' ↦ by
        ext t
        change bDual.repr.symm (Finsupp.equivFunOnFinite.symm
          fun i ↦ x' (Sum.inr (idxE (t, i)))) = 0
        simp [hx', hzeroF])
      (hB_unit N).unit N.1 N.2 (hB_unit N).unit_spec (hM0_gsp N)
  let G := symplecticGroup (Fin r) F
  let X := {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F //
      IsGSpMatrix r γ A ∧ A.charpoly = (p * gammaDual γ p) ^ e}
  let embGL : GL (Fin e) K →* G :=
    { toFun := fun C ↦
        ⟨LinearMap.toMatrix bW bW (blockOp C.1 (((C⁻¹ : GL (Fin e) K) : _root_.Matrix _ _ K)ᵀ)), by
          have h := hblockOp_gsp C.1 (((C⁻¹ : GL (Fin e) K) : _root_.Matrix _ _ K)ᵀ) 1 (by
            rw [Matrix.transpose_transpose, map_one, one_smul, Units.inv_mul])
          exact isGSpMatrix_one_iff_mem_symplecticGroup.mp h⟩
      map_one' := by
        apply Subtype.ext
        have : blockOp (1 : _root_.Matrix (Fin e) (Fin e) K) 1 = LinearMap.id := by
          refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_ <;> simp [blockOp, conjBlockOp]
        simp [this]
      map_mul' := fun C₁ C₂ ↦ by
        apply Subtype.ext
        have hcomp : blockOp (C₁ * C₂).1 (((C₁ * C₂)⁻¹ : GL (Fin e) K).1ᵀ) =
            (blockOp C₁.1 (C₁⁻¹ : GL (Fin e) K).1ᵀ).comp
              (blockOp C₂.1 (C₂⁻¹ : GL (Fin e) K).1ᵀ) := by
          refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_ <;>
            simp [blockOp, conjBlockOp, _root_.mul_inv_rev, Matrix.transpose_mul,
              Matrix.mulVec_mulVec]
        change LinearMap.toMatrix bW bW _ = _
        rw [hcomp, LinearMap.toMatrix_comp bW bW bW]; rfl }
  have hemb_inj : Function.Injective embGL := by
    intro C₁ C₂ hEq
    have hlin := (LinearMap.toMatrix bW bW).injective (congrArg Subtype.val hEq)
    apply Units.ext; ext i j
    have hv := congrArg (fun f : W →ₗ[F] W ↦ (f (Pi.single j 1, 0)).1 i) hlin
    simpa [blockOp, conjBlockOp, Matrix.mulVec, dotProduct, Pi.single_apply] using hv
  let H : Subgroup G := embGL.range
  have hH_card : Nat.card H = Nat.card (GL (Fin e) K) :=
    (Nat.card_congr (Equiv.ofInjective embGL hemb_inj)).symm
  let eH : H ≃ GL (Fin e) K := (Equiv.ofInjective embGL hemb_inj).symm
  have heH_spec : ∀ h : H, h.1 = embGL (eH h) := fun h ↦
    (congrArg Subtype.val ((Equiv.ofInjective embGL hemb_inj).apply_symm_apply h)).symm
  have heH_inv : ∀ h : H, eH h⁻¹ = (eH h)⁻¹ := fun h ↦ by
    apply hemb_inj; rw [← heH_spec h⁻¹, map_inv, ← heH_spec h]; rfl
  let act : H → NilpK → NilpK := fun h N ↦
    ⟨(eH h).1 * N.1 * ((eH h)⁻¹ : GL (Fin e) K).1, isNilpotent_unit_conj (eH h) N.2⟩
  let ψ : G × NilpK → X := fun ⟨g, N⟩ ↦
    ⟨g.1 * M0 N * (g⁻¹).1,
     by
       have hg : IsGSpMatrix r 1 g.1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr g.2
       have hgi : IsGSpMatrix r 1 (g⁻¹).1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr (g⁻¹).2
       simpa using (hg.mul (hM0_gsp N)).mul hgi,
     by
       rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
       have h1 : ((g⁻¹).1 : _root_.Matrix _ _ F) * g.1 = 1 :=
         congrArg (fun x : G ↦ x.1) (inv_mul_cancel g)
       rw [h1, Matrix.one_mul, hM0_char N]⟩
  have hM0_conj : ∀ (C : GL (Fin e) K) (N : NilpK),
      (embGL C).1 * M0 ⟨(C⁻¹ : GL (Fin e) K).1 * N.1 * C.1,
        by simpa using isNilpotent_unit_conj C⁻¹ N.2⟩ * ((embGL C)⁻¹).1 = M0 N := by
    intro C N
    set N' : NilpK := ⟨(C⁻¹ : GL (Fin e) K).1 * N.1 * C.1, _⟩
    have hCi : ((embGL C)⁻¹).1 = (embGL C⁻¹).1 := by rw [← map_inv]
    rw [hCi]
    dsimp only [M0, embGL, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← LinearMap.toMatrix_comp bW bW bW, ← LinearMap.toMatrix_comp bW bW bW]
    apply congrArg (LinearMap.toMatrix bW bW)
    set uB := (hB_unit N).unit
    set uB' := (hB_unit N').unit
    have huB_eq : C.1 * uB'.1 * (C⁻¹ : GL (Fin e) K).1 = uB.1 := by
      have h1 : uB.1 = α • 1 + N.1 := (hB_unit N).unit_spec
      have h2 : uB'.1 = α • 1 + N'.1 := (hB_unit N').unit_spec
      rw [h1, h2]
      dsimp only [N']
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Units.mul_inv]
      congr 1
      calc C.1 * ((C⁻¹ : GL (Fin e) K).1 * N.1 * C.1) * (C⁻¹ : GL (Fin e) K).1
          = (C.1 * (C⁻¹ : GL (Fin e) K).1) * N.1 * (C.1 * (C⁻¹ : GL (Fin e) K).1) := by
            simp only [Matrix.mul_assoc]
        _ = N.1 := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
    have huBinv_eq : (C⁻¹ : GL (Fin e) K).1ᵀ * ((uB'⁻¹ : _) : _root_.Matrix _ _ K)ᵀ * C.1ᵀ =
        ((uB⁻¹ : _) : _root_.Matrix _ _ K)ᵀ := by
      have hinv : C.1 * ((uB'⁻¹ : _) : _root_.Matrix _ _ K) * (C⁻¹ : GL (Fin e) K).1 =
          ((uB⁻¹ : _) : _root_.Matrix _ _ K) := by
        have hmul : (C.1 * ((uB'⁻¹ : _) : _root_.Matrix _ _ K) * (C⁻¹ : GL (Fin e) K).1) * uB.1 =
            1 := by
          rw [← huB_eq]
          calc C.1 * ((uB'⁻¹ : _) : _root_.Matrix _ _ K) * (C⁻¹ : GL (Fin e) K).1 *
                (C.1 * uB'.1 * (C⁻¹ : GL (Fin e) K).1)
              = C.1 * ((uB'⁻¹ : _) : _root_.Matrix _ _ K) *
                  ((C⁻¹ : GL (Fin e) K).1 * C.1) * uB'.1 * (C⁻¹ : GL (Fin e) K).1 := by
                simp only [Matrix.mul_assoc]
            _ = C.1 * (((uB'⁻¹ : _) : _root_.Matrix _ _ K) * uB'.1) * (C⁻¹ : GL (Fin e) K).1 := by
                rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, Units.mul_inv]
        calc C.1 * ((uB'⁻¹ : _) : _root_.Matrix _ _ K) * (C⁻¹ : GL (Fin e) K).1
            = (C.1 * ((uB'⁻¹ : _) : _root_.Matrix _ _ K) * (C⁻¹ : GL (Fin e) K).1) *
                (uB.1 * ((uB⁻¹ : _) : _root_.Matrix _ _ K)) := by rw [Units.mul_inv, Matrix.mul_one]
          _ = ((C.1 * ((uB'⁻¹ : _) : _root_.Matrix _ _ K) * (C⁻¹ : GL (Fin e) K).1) * uB.1) *
                ((uB⁻¹ : _) : _root_.Matrix _ _ K) := by simp only [Matrix.mul_assoc]
          _ = ((uB⁻¹ : _) : _root_.Matrix _ _ K) := by rw [hmul, Matrix.one_mul]
      simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hinv
    refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_
    · simp only [LinearMap.comp_apply, blockOp, conjBlockOp, LinearMap.coe_mk, AddHom.coe_mk,
        inv_inv, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc, huB_eq]
    · simp only [LinearMap.comp_apply, blockOp, conjBlockOp, LinearMap.coe_mk, AddHom.coe_mk,
        inv_inv, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Matrix.mul_assoc, huBinv_eq]
  have hinv : ∀ (g : G) (N : NilpK) (h : H), ψ (g * h.1, act h⁻¹ N) = ψ (g, N) := by
    intro g N h
    apply Subtype.ext
    let N' : NilpK := ⟨((eH h)⁻¹ : GL (Fin e) K).1 * N.1 * (eH h).1,
      isNilpotent_unit_conj ((eH h)⁻¹) N.2⟩
    have hact : act h⁻¹ N = N' := by apply Subtype.ext; simp [act, heH_inv h, N']
    dsimp only [ψ]
    rw [hact]
    have hgh : ((g * h.1 : G).1 : _root_.Matrix _ _ F) = g.1 * (embGL (eH h)).1 := by
      rw [← heH_spec h]; rfl
    have hghi : (((g * h.1)⁻¹ : G).1 : _root_.Matrix _ _ F) = ((embGL (eH h))⁻¹).1 * (g⁻¹).1 := by
      rw [_root_.mul_inv_rev, ← heH_spec h]; rfl
    rw [hgh, hghi]
    calc g.1 * (embGL (eH h)).1 * M0 N' * (((embGL (eH h))⁻¹).1 * (g⁻¹).1)
        = g.1 * ((embGL (eH h)).1 * M0 N' * ((embGL (eH h))⁻¹).1) * (g⁻¹).1 := by
          simp only [Matrix.mul_assoc]
      _ = g.1 * M0 N * (g⁻¹).1 := by rw [hM0_conj (eH h) N]
  let N0 : NilpK := ⟨0, IsNilpotent.zero⟩
  let S0 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F := M0 N0
  have hS0_eq : S0 = LinearMap.toMatrix bW bW
      (blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1)) := by
    dsimp only [S0, M0, N0]
    apply congrArg (LinearMap.toMatrix bW bW)
    set uB := (hB_unit ⟨0, IsNilpotent.zero⟩).unit
    have huB : uB.1 = α • 1 := by
      rw [(hB_unit ⟨0, IsNilpotent.zero⟩).unit_spec]; simp
    have huBinv : ((uB⁻¹ : _) : _root_.Matrix (Fin e) (Fin e) K) = α⁻¹ • 1 := by
      have hα_one : (α • (1 : _root_.Matrix (Fin e) (Fin e) K)) * (α⁻¹ • 1) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul,
          Matrix.one_mul]
      calc ((uB⁻¹ : _) : _root_.Matrix _ _ K)
          = ((uB⁻¹ : _) : _root_.Matrix _ _ K) * (uB.1 * (α⁻¹ • 1)) := by
            rw [huB, hα_one, Matrix.mul_one]
        _ = (((uB⁻¹ : _) : _root_.Matrix _ _ K) * uB.1) * (α⁻¹ • 1) := by rw [Matrix.mul_assoc]
        _ = α⁻¹ • 1 := by rw [Units.inv_mul, Matrix.one_mul]
    rw [huB, huBinv, Matrix.transpose_smul, Matrix.transpose_one, smul_smul]
  have hcop_pp : IsCoprime p (gammaDual γ p) := by
    refine isCoprime_of_irreducible_dvd (fun ⟨h1, _⟩ ↦ hmon.ne_zero h1) fun q hq hqp hqp' ↦ ?_
    have hq_ass1 : Associated q p := dvd_dvd_iff_associated.mp ⟨hqp, by
      obtain ⟨u, hu⟩ := hqp
      rcases hirr.isUnit_or_isUnit hu with h1 | h2
      · exact absurd h1 hq.not_isUnit
      · obtain ⟨u', hu'⟩ := h2
        exact ⟨((u'⁻¹ : F[X]ˣ) : F[X]), by rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]⟩⟩
    have hq_ass2 : Associated q (gammaDual γ p) := dvd_dvd_iff_associated.mp ⟨hqp', by
      obtain ⟨u, hu⟩ := hqp'
      rcases (gammaDual_irreducible hγ hmon hp0 hirr).isUnit_or_isUnit hu with h1 | h2
      · exact absurd h1 hq.not_isUnit
      · obtain ⟨u', hu'⟩ := h2
        exact ⟨((u'⁻¹ : F[X]ˣ) : F[X]), by rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]⟩⟩
    exact hne (Polynomial.eq_of_monic_of_associated hmon (gammaDual_monic γ hp0)
      (hq_ass1.symm.trans hq_ass2))
  have hsep_pp : IsCoprime (p * gammaDual γ p) (Polynomial.derivative (p * gammaDual γ p)) := by
    have hp_sep : IsCoprime p (Polynomial.derivative p) :=
      separable_of_monic_irreducible_of_finite hmon hirr
    have hp'_sep : IsCoprime (gammaDual γ p) (Polynomial.derivative (gammaDual γ p)) :=
      separable_of_monic_irreducible_of_finite (gammaDual_monic γ hp0)
        (gammaDual_irreducible hγ hmon hp0 hirr)
    rw [Polynomial.derivative_mul]
    refine IsCoprime.mul_left ?_ ?_
    · simpa [mul_comm] using
        (hp_sep.mul_right hcop_pp).add_mul_right_right (Polynomial.derivative (gammaDual γ p))
    · simpa [add_comm, mul_comm] using
        (hp'_sep.mul_right hcop_pp.symm).add_mul_right_right (Polynomial.derivative p)
  have hdual_ann : Polynomial.aeval (algebraMap F K γ * α⁻¹) (gammaDual γ p) = 0 := by
    let uα : Kˣ := Units.mk0 α hα_ne
    have h1 := aeval_smul_inv_gammaDual (R := K) γ p uα
    have h2 : γ • ((uα⁻¹ : Kˣ) : K) = algebraMap F K γ * α⁻¹ := by simp [uα, Algebra.smul_def]
    rw [h2, show (uα : K) = α from rfl, hα_p, mul_zero, smul_zero, smul_zero] at h1
    exact h1
  have hS0_op_poly : ∀ (q : F[X]) (u v : Fin e → K),
      Polynomial.aeval (blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1)) q (u, v) =
        (Polynomial.aeval α q • u, Polynomial.aeval (algebraMap F K γ * α⁻¹) q • v) := by
    intro q u v
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
      exact Prod.ext (add_smul _ _ _).symm (add_smul _ _ _).symm
    | monomial m c =>
      have hpow : ∀ t : ℕ,
          (blockOp (α • 1) ((algebraMap F K γ * α⁻¹) • 1) ^ t) (u, v) =
            (α ^ t • u, (algebraMap F K γ * α⁻¹) ^ t • v) := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', mul_apply_eq_comp, iht]
          apply Prod.ext <;> ext i <;>
            simp [blockOp, conjBlockOp, Matrix.smul_mulVec, pow_succ', mul_assoc]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow]
      apply Prod.ext <;> ext i
      · change c • (α ^ m • u) i = ((algebraMap F K c * α ^ m) • u) i
        simp [Algebra.smul_def, mul_assoc]
      · change c • ((algebraMap F K γ * α⁻¹) ^ m • v) i =
          ((algebraMap F K c * (algebraMap F K γ * α⁻¹) ^ m) • v) i
        simp [Algebra.smul_def, mul_assoc]
  have hS0_spec : ∀ N : NilpK,
      Commute (M0 N) S0 ∧ Polynomial.aeval S0 (p * gammaDual γ p) = 0 ∧
        IsNilpotent (M0 N - S0) := fun N ↦
    conjPair_semisimple_spec e bW hα_p hα_ne hdual_ann hB_unit S0 hS0_eq hS0_op_poly N
  have huniq : ∀ {g₁ g₂ : G} {N₁ N₂ : NilpK}, ψ (g₁, N₁) = ψ (g₂, N₂) →
      ∃ h : H, g₂ = g₁ * h.1 ∧ N₂ = act h⁻¹ N₁ := by
    intro g₁ g₂ N₁ N₂ hEq
    obtain ⟨C, hg₂, hN₂⟩ := conjPair_orbit_unique e bW hωW_eq hcop_pp hsep_pp hdual_ann
      hB_unit M0 (fun _ ↦ rfl) hM0_char S0 hS0_eq hS0_op_poly hS0_spec (congrArg Subtype.val hEq)
    let hH : H := ⟨embGL C, ⟨C, rfl⟩⟩
    have heH_h : eH hH = C := by apply hemb_inj; rw [← heH_spec hH]
    refine ⟨hH, Subtype.ext hg₂, ?_⟩
    apply Subtype.ext
    dsimp only [act]
    rw [heH_inv hH, inv_inv, heH_h]
    exact hN₂
  have hsurj : Function.Surjective ψ := by
    intro ⟨A, hAgsp, hAchar⟩
    obtain ⟨gP, N, hAP⟩ := exists_conjPair_normal_form hγ hmon hirr hp0 e bW hωW_eq hcop_pp hsep_pp
      hB_unit hAgsp hAchar
    refine ⟨(gP, N), Subtype.ext ?_⟩
    dsimp only [ψ]
    have hgi : gP.1 * ((gP⁻¹).1 : _root_.Matrix _ _ F) = 1 :=
      congrArg (fun x : G ↦ x.1) (mul_inv_cancel gP)
    calc gP.1 * M0 N * (gP⁻¹).1 = (A * gP.1) * (gP⁻¹).1 := by rw [← hAP]
      _ = A * (gP.1 * (gP⁻¹).1) := Matrix.mul_assoc _ _ _
      _ = A := by rw [hgi, Matrix.mul_one]
  have hcount := natCard_mul_eq_of_free_orbit_fibers H act ψ hsurj hinv huniq
  rw [hH_card] at hcount
  have hGL_pos : 0 < Nat.card (GL (Fin e) K) := Nat.card_pos
  have hnil_le := card_sub_one_pow_mul_natCard_isNilpotent_le_GL (F := K) e
  rw [hcard_K] at hnil_le
  have hpow_le : (Fintype.card F - 1) ^ (d * e) ≤ (Fintype.card F ^ d - 1) ^ e :=
    sub_one_pow_mul_le_pow_sub_one_pow Fintype.card_pos hd_pos e
  have hmul_le : ((Fintype.card F - 1) ^ r * Nat.card X) * Nat.card (GL (Fin e) K) ≤
      Nat.card G * Nat.card (GL (Fin e) K) :=
    calc ((Fintype.card F - 1) ^ r * Nat.card X) * Nat.card (GL (Fin e) K)
        = (Fintype.card F - 1) ^ r * (Nat.card X * Nat.card (GL (Fin e) K)) := mul_assoc _ _ _
      _ = (Fintype.card F - 1) ^ r * (Nat.card G * Nat.card NilpK) := by rw [hcount]
      _ = Nat.card G * ((Fintype.card F - 1) ^ (d * e) * Nat.card NilpK) := by ring
      _ ≤ Nat.card G * ((Fintype.card F ^ d - 1) ^ e * Nat.card NilpK) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
      _ ≤ Nat.card G * Nat.card (GL (Fin e) K) := Nat.mul_le_mul_left _ hnil_le
  exact Nat.le_of_mul_le_mul_right hmul_le hGL_pos

end Type1

end PaperLib.Matrix
