module

public import PaperLib.LinearAlgebra.Matrix.SymplecticPrimaryBounds

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic

/-!
# Type 2 Self-Dual Unitary Primary Fiber Bound in $\mathrm{GSp}(2r, F)^\gamma$

This module proves the Type 2 primary characteristic-polynomial fiber bound for $P = s^f$, where
$s \in F[X]$ is a $\gamma$-self-dual monic irreducible polynomial not dividing $X^2 - \gamma$ over
a finite field $F$ with $(2 : F) \ne 0$. Constructing the non-trivial involution
$\sigma(\alpha) = \gamma \alpha^{-1}$ on $K = F[X]/(s)$ shows $\deg s = 2c$ is even and yields
a free-orbit double counting
$$\#\mathcal{F}(2cf, s^f) \cdot \#\mathrm{U}(f, K, \sigma)
  = \#\mathrm{Sp}(2cf, F) \cdot \#\mathrm{Unip}(\mathrm{U}(f, K, \sigma)),$$
from which the unitary unipotent bound in `FiniteUnitaryUnipotent` implies
$(|F| - 1)^{cf} \cdot \#\mathcal{F}(2cf, s^f) \le \#\mathrm{Sp}(2cf, F)$.

## Main results

* `PaperLib.Matrix.exists_half_natDegree_of_gammaDual_eq`: any monic irreducible $\gamma$-self-dual
  polynomial $s \nmid X^2 - \gamma$ over a finite field of odd characteristic has even degree $2c$
  with $c \ge 1$.
* `PaperLib.Matrix.card_isGSpMatrix_charpoly_selfDual_unitary_pow_le`: Type 2 primary bound.

## References

* N. Chavdarov, *The generic irreducibility of the numerator of the zeta function in a family of
  curves with large monodromy*, Duke Math. J. 87 (1997), no. 1, 151–180, §3.
* D. E. Taylor, *The Geometry of the Classical Groups*, Heldermann Verlag, 1992, Chapter 10.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Polynomial

section Type2

private lemma adjoinRoot_root_aeval_and_ne_zero {F : Type*} [Field F] {s : F[X]}
    [Fact (Irreducible s)] (hs0 : s.coeff 0 ≠ 0) :
    Polynomial.aeval (AdjoinRoot.root s) s = 0 ∧ AdjoinRoot.root s ≠ 0 := by
  have hα_s : Polynomial.aeval (AdjoinRoot.root s) s = 0 := by
    rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root s
  refine ⟨hα_s, fun h0 ↦ ?_⟩
  have h1 := hα_s
  rw [Polynomial.aeval_def, h0, Polynomial.eval₂_at_zero] at h1
  exact hs0 ((algebraMap F (AdjoinRoot s)).injective (h1.trans (map_zero _).symm))

/-- Helper: construct the non-trivial $F$-algebra involution $\sigma(\alpha) = \gamma \alpha^{-1}$
on $K = \mathrm{AdjoinRoot}\,s$ for a $\gamma$-self-dual irreducible $s \nmid X^2 - \gamma$. -/
private theorem exists_selfDualInvolution {F : Type*} [Field F] {γ : F} (hγ : γ ≠ 0)
    {s : F[X]} [Fact (Irreducible s)] (_hmon : s.Monic) (_hirr : Irreducible s)
    (hs0 : s.coeff 0 ≠ 0) (hself : gammaDual γ s = s) :
    ∃ σ : AdjoinRoot s ≃ₐ[F] AdjoinRoot s,
      σ (AdjoinRoot.root s) = algebraMap F (AdjoinRoot s) γ * (AdjoinRoot.root s)⁻¹ ∧
      Function.Involutive σ := by
  let K := AdjoinRoot s
  let α : K := AdjoinRoot.root s
  obtain ⟨hα_s, hα_ne⟩ := adjoinRoot_root_aeval_and_ne_zero hs0
  have hdual_ann : Polynomial.aeval (algebraMap F K γ * α⁻¹) s = 0 := by
    let uα : Kˣ := Units.mk0 α hα_ne
    have h1 := aeval_smul_inv_gammaDual (R := K) γ s uα
    have h2 : γ • ((uα⁻¹ : Kˣ) : K) = algebraMap F K γ * α⁻¹ := by simp [uα, Algebra.smul_def]
    rw [h2, show (uα : K) = α from rfl, hα_s, mul_zero, smul_zero, smul_zero] at h1
    exact (congrArg (Polynomial.aeval (algebraMap F K γ * α⁻¹)) hself).symm.trans h1
  let σHom : K →ₐ[F] K :=
    AdjoinRoot.liftAlgHom s (Algebra.ofId F K) (algebraMap F K γ * α⁻¹) hdual_ann
  have hσ_α : σHom α = algebraMap F K γ * α⁻¹ := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hσ_comp : σHom.comp σHom = AlgHom.id F K := by
    apply AdjoinRoot.algHom_ext
    change σHom (σHom α) = α
    rw [hσ_α, map_mul, AlgHom.commutes, map_inv₀, hσ_α]
    have hγK : algebraMap F K γ ≠ 0 := fun h0 ↦
      hγ ((algebraMap F K).injective (h0.trans (map_zero _).symm))
    field_simp [hγK, hα_ne]
  exact ⟨AlgEquiv.ofAlgHom σHom σHom hσ_comp hσ_comp, hσ_α,
    fun x ↦ AlgHom.congr_fun hσ_comp x⟩

/-- If `s` is monic irreducible $\gamma$-self-dual over a finite field $F$ with $(2 : F) \ne 0$
and $s \nmid X^2 - \gamma$, then `s.natDegree` is even and positive. -/
theorem exists_half_natDegree_of_gammaDual_eq {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {γ : F} (hγ : γ ≠ 0) {s : F[X]} (hmon : s.Monic) (hirr : Irreducible s)
    (hs0 : s.coeff 0 ≠ 0) (hself : gammaDual γ s = s)
    (hne_dvd : ¬(s ∣ X ^ 2 - Polynomial.C γ)) :
    ∃ c : ℕ, 1 ≤ c ∧ s.natDegree = 2 * c := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fact (Irreducible s) := ⟨hirr⟩
  let K := AdjoinRoot s
  let α : K := AdjoinRoot.root s
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have : FiniteDimensional F K := pb.finite
  have : Finite K := Module.finite_of_finite F
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨σ, hσ_α, hσ_invol⟩ := exists_selfDualInvolution hγ hmon hirr hs0 hself
  obtain ⟨_, hα_ne⟩ := adjoinRoot_root_aeval_and_ne_zero hs0
  have hσ_ne : σ ≠ AlgEquiv.refl := by
    intro hEq
    have h1 : σ α = α := congrArg (fun f : K ≃ₐ[F] K ↦ f α) hEq
    rw [hσ_α] at h1
    have hsq : α ^ 2 = algebraMap F K γ := by
      have := congrArg (· * α) h1
      rw [mul_assoc, inv_mul_cancel₀ hα_ne, mul_one, ← sq] at this
      exact this.symm
    have hroot : Polynomial.aeval α (X ^ 2 - Polynomial.C γ) = 0 := by
      simp [hsq]
    have hmk : AdjoinRoot.mk s (X ^ 2 - Polynomial.C γ) = 0 := by
      rwa [AdjoinRoot.aeval_eq] at hroot
    exact hne_dvd (AdjoinRoot.mk_eq_zero.mp hmk)
  obtain ⟨c, _, hc_pos, hdim, _, _, _, _⟩ :=
    exists_involution_eq_pow_of_ne_id h2 σ hσ_invol hσ_ne
  refine ⟨c, hc_pos, ?_⟩
  rw [← hdim, Module.finrank_eq_card_basis pb.basis, Fintype.card_fin, AdjoinRoot.powerBasis_dim]

private theorem exists_unitary_normal_form {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) {γ : F} (hγ : γ ≠ 0) {s : F[X]} [Fact (Irreducible s)]
    (hs0 : s.coeff 0 ≠ 0) (hself : gammaDual γ s = s)
    (hsep : IsCoprime s (Polynomial.derivative s)) {c : ℕ} (f : ℕ)
    (σ : AdjoinRoot s ≃ₐ[F] AdjoinRoot s)
    (hσ_α : σ (AdjoinRoot.root s) = algebraMap F (AdjoinRoot s) γ * (AdjoinRoot.root s)⁻¹)
    (hσ_invol : Function.Involutive σ)
    (η : AdjoinRoot s) (hc_pos : 1 ≤ c)
    (hdimK : Module.finrank F (AdjoinRoot s) = 2 * c)
    (hη_ne : η ≠ 0) (hση : σ η = -η)
    [FiniteDimensional F (AdjoinRoot s)] [Fintype (AdjoinRoot s)]
    [Algebra.IsSeparable F (AdjoinRoot s)]
    (hcard_K : Fintype.card (AdjoinRoot s) = (Fintype.card F ^ c) ^ 2)
    (hσ_pow : ∀ x : AdjoinRoot s, σ x = x ^ (Fintype.card F ^ c))
    (bW : Module.Basis (Fin (c * f) ⊕ Fin (c * f)) F (Fin f → AdjoinRoot s))
    (hωW_repr : ∀ x y : Fin f → AdjoinRoot s,
      stdSympForm (c * f) F (bW.repr x) (bW.repr y) =
        Algebra.trace F (AdjoinRoot s) (η * hermitianPair σ.toRingEquiv x y))
    (hhp_mulVec : ∀ (M : _root_.Matrix (Fin f) (Fin f) (AdjoinRoot s))
      (x y : Fin f → AdjoinRoot s),
      hermitianPair σ.toRingEquiv (M *ᵥ x) (M *ᵥ y) =
        ∑ j : Fin f, ∑ k : Fin f,
          x j * (conjTransposeMap σ.toRingEquiv M * M) k j * σ.toRingEquiv (y k))
    {A : _root_.Matrix (Fin (c * f) ⊕ Fin (c * f)) (Fin (c * f) ⊕ Fin (c * f)) F}
    (hAgsp : IsGSpMatrix (c * f) γ A) (hAchar : A.charpoly = s ^ f) :
    ∃ (gP : symplecticGroup (Fin (c * f)) F)
      (UK_el : {U : UnitaryGroup (Fin f) σ.toRingEquiv // IsNilpotent (U.1.1 - 1)}),
      A * gP.1 = gP.1 * LinearMap.toMatrix bW bW
        ((Matrix.toLin' (AdjoinRoot.root s • UK_el.1.1.1)).restrictScalars F) := by
  classical
  let r : ℕ := c * f
  let K := AdjoinRoot s
  let α : K := AdjoinRoot.root s
  let σR : K ≃+* K := σ.toRingEquiv
  have hσR_apply : ∀ x : K, σR x = σ x := fun _ ↦ rfl
  have hσR_pow : ∀ x : K, σR x = x ^ (Fintype.card F ^ c) := hσ_pow
  have h2K : (2 : K) ≠ 0 := fun h ↦
    h2 ((algebraMap F K).injective (by rw [map_ofNat, map_zero]; exact h))
  obtain ⟨hα_s, hα_ne⟩ := adjoinRoot_root_aeval_and_ne_zero hs0
  let W := Fin f → K
  let G := symplecticGroup (Fin r) F
  let UK := UnitaryGroup (Fin f) σR
  let UnipU := {U : UK // IsNilpotent (U.1.1 - 1)}
  obtain ⟨S, U, hSgsp, hSs, _, hU_nil, hcomm_SU, hAU, _⟩ :=
    semisimple_part_isGSpMatrix_and_unipotent hγ hs0 hself hsep hAgsp
      (by rw [← hAchar]; exact Matrix.aeval_self_charpoly A)
  let V := Fin r ⊕ Fin r → F
  let fS : V →ₗ[F] V := Matrix.toLin' S
  have hfS_s : Polynomial.aeval fS s = 0 := by
    apply LinearMap.toMatrixAlgEquiv'.injective
    have hto : LinearMap.toMatrixAlgEquiv' fS = S := LinearMap.toMatrix'_toLin' S
    rw [← Polynomial.aeval_algHom_apply, map_zero, hto]
    exact hSs
  let actK : K →ₐ[F] Module.End F V := adjoinRootLiftAlgHom s fS hfS_s
  let : Module K V := Module.compHom V actK.toRingHom
  let : IsScalarTower F K V := IsScalarTower.of_algebraMap_smul fun a x ↦ by
    change actK (algebraMap F K a) x = a • x; rw [actK.commutes]; rfl
  have hα_smul : ∀ x : V, α • x = S *ᵥ x := fun x ↦ by
    change actK α x = S *ᵥ x; rw [adjoinRootLiftAlgHom_root]; rfl
  have hσα_smul : ∀ x : V, σ α • x = sympAdjoint S *ᵥ x := fun x ↦ by
    have hS_inv : ∀ z : V, S *ᵥ (α⁻¹ • z) = z := fun z ↦ by
      rw [← hα_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
    calc σ α • x = (algebraMap F K γ * α⁻¹) • x := by rw [hσ_α]
      _ = γ • (α⁻¹ • x) := by rw [mul_smul, algebraMap_smul]
      _ = (γ • (1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)) *ᵥ (α⁻¹ • x) := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (sympAdjoint S * S) *ᵥ (α⁻¹ • x) := by rw [isGSpMatrix_iff_sympAdjoint_mul.mp hSgsp]
      _ = sympAdjoint S *ᵥ (S *ᵥ (α⁻¹ • x)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = sympAdjoint S *ᵥ x := by rw [hS_inv]
  have hω_smul : ∀ (a : K) (x y : V),
      stdSympForm r F (a • x) y = stdSympForm r F x (σ a • y) := by
    intro a x y
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [← AdjoinRoot.aeval_eq q]
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, map_add, add_smul, add_smul, map_add, LinearMap.add_apply, map_add, ih₁, ih₂]
    | monomial m b =>
      rw [Polynomial.aeval_monomial, map_mul, AlgEquiv.commutes, map_pow, mul_smul, mul_smul]
      have hL : (algebraMap F K b) • (α ^ m • x) = b • (α ^ m • x) := algebraMap_smul K b _
      have hR : (algebraMap F K b) • (σ α ^ m • y) = b • (σ α ^ m • y) := algebraMap_smul K b _
      rw [hL, hR, (stdSympForm r F).map_smul b, LinearMap.smul_apply,
        (stdSympForm r F x).map_smul b]
      congr 1
      clear hL hR
      induction m generalizing x y with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', pow_succ, mul_smul, mul_smul, hα_smul, stdSympForm_mulVec_left, ← hσα_smul]
        exact ihm x (σ α • y)
  have hex_β : ∀ x y : V,
      ∃! z : K, ∀ a : K, Algebra.trace F K (a * z) = stdSympForm r F (a • x) y := fun x y ↦ by
    have h := existsUnique_trace_mul_eq (K := K)
      { toFun := fun a ↦ stdSympForm r F (a • x) y
        map_add' := fun a₁ a₂ ↦ by rw [add_smul, map_add, LinearMap.add_apply]
        map_smul' := fun b a ↦ by
          rw [Algebra.smul_def, mul_smul, algebraMap_smul K, map_smul, LinearMap.smul_apply,
            RingHom.id_apply] }
    convert h using 2 with z
    exact forall_congr' fun a ↦ by rw [mul_comm]; rfl
  let β : V → V → K := fun x y ↦ (hex_β x y).choose
  have hβ_spec : ∀ (x y : V) (a : K), Algebra.trace F K (a * β x y) = stdSympForm r F (a • x) y :=
    fun x y ↦ (hex_β x y).choose_spec.1
  have hβ_uniq : ∀ {x y : V} {z : K},
      (∀ a : K, Algebra.trace F K (a * z) = stdSympForm r F (a • x) y) → z = β x y :=
    fun hz ↦ (hex_β _ _).choose_spec.2 _ hz
  let Hform : V → V → K := fun x y ↦ η⁻¹ * β x y
  have hH_add₁ : ∀ u₁ u₂ v : V, Hform (u₁ + u₂) v = Hform u₁ v + Hform u₂ v := fun u₁ u₂ v ↦ by
    dsimp only [Hform]; rw [← mul_add]; congr 1
    exact (hβ_uniq fun a ↦ by
      rw [mul_add, map_add, hβ_spec, hβ_spec, smul_add, map_add, LinearMap.add_apply]).symm
  have hH_smul₁ : ∀ (a : K) (u v : V), Hform (a • u) v = a * Hform u v := fun a u v ↦ by
    dsimp only [Hform]; rw [mul_left_comm]; congr 1
    exact (hβ_uniq fun b ↦ by rw [← mul_assoc, hβ_spec, mul_smul]).symm
  have hH_sym : ∀ u v : V, Hform v u = σR (Hform u v) := fun u v ↦ by
    have hβ_skew : β v u = -σ (β u v) := by
      symm
      apply hβ_uniq
      intro a
      calc Algebra.trace F K (a * (-σ (β u v)))
          = -Algebra.trace F K (a * σ (β u v)) := by rw [mul_neg, map_neg]
        _ = -Algebra.trace F K (σ (a * σ (β u v))) := by rw [trace_algEquiv_apply σ]
        _ = -Algebra.trace F K (σ a * β u v) := by rw [map_mul, hσ_invol]
        _ = -stdSympForm r F (σ a • u) v := by rw [hβ_spec]
        _ = -stdSympForm r F u (a • v) := by rw [hω_smul, hσ_invol]
        _ = stdSympForm r F (a • v) u := by rw [stdSympForm_skew, neg_neg]
    dsimp only [Hform]
    rw [hβ_skew, hσR_apply, map_mul, map_inv₀, hση, inv_neg, neg_mul, mul_neg]
  have hH_nd : ∀ u : V, (∀ v : V, Hform u v = 0) → u = 0 := fun u hu ↦ by
    apply stdSympForm_nondegenerate
    intro v
    have hβ0 : β u v = 0 := (mul_eq_zero.mp (hu v)).resolve_left (inv_ne_zero hη_ne)
    have h1 := hβ_spec u v 1
    rw [one_smul, hβ0, mul_zero, map_zero] at h1
    exact h1.symm
  have : FiniteDimensional K V := Module.Finite.of_restrictScalars_finite F K V
  obtain ⟨bV', hbV'⟩ := exists_orthonormal_basis_hermitian hcard_K hσR_pow h2K Hform
    hH_add₁ hH_smul₁ hH_sym hH_nd
  have hdim_KV : Module.finrank K V = f := by
    have hmul := Module.finrank_mul_finrank F K V
    rw [hdimK, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hmul
    have h2c : 0 < 2 * c := by omega
    exact Nat.eq_of_mul_eq_mul_left h2c (by rw [hmul]; ring)
  let bV : Module.Basis (Fin f) K V := bV'.reindex (finCongr hdim_KV)
  have hbV : ∀ i j : Fin f, Hform (bV i) (bV j) = if i = j then 1 else 0 := fun i j ↦ by
    simpa [bV] using hbV' ((finCongr hdim_KV).symm i) ((finCongr hdim_KV).symm j)
  let φW : W ≃ₗ[K] V := bV.equivFun.symm
  have hH_add₂ : ∀ u v₁ v₂ : V, Hform u (v₁ + v₂) = Hform u v₁ + Hform u v₂ := fun u v₁ v₂ ↦ by
    calc Hform u (v₁ + v₂) = σR (σR (Hform u (v₁ + v₂))) := by
          rw [hσR_apply, hσR_apply]; exact (hσ_invol _).symm
      _ = σR (Hform (v₁ + v₂) u) := by rw [← hH_sym]
      _ = σR (Hform v₁ u + Hform v₂ u) := by rw [hH_add₁]
      _ = σR (Hform v₁ u) + σR (Hform v₂ u) := map_add σR _ _
      _ = Hform u v₁ + Hform u v₂ := by rw [← hH_sym, ← hH_sym]
  have hH_smul₂ : ∀ (a : K) (u v : V), Hform u (a • v) = σR a * Hform u v := fun a u v ↦ by
    calc Hform u (a • v) = σR (σR (Hform u (a • v))) := by
          rw [hσR_apply, hσR_apply]; exact (hσ_invol _).symm
      _ = σR (Hform (a • v) u) := by rw [← hH_sym]
      _ = σR (a * Hform v u) := by rw [hH_smul₁]
      _ = σR a * σR (Hform v u) := map_mul σR _ _
      _ = σR a * Hform u v := by rw [← hH_sym]
  have hH_sum₁ : ∀ (s : Finset (Fin f)) (g : Fin f → V) (v : V),
      Hform (∑ i ∈ s, g i) v = ∑ i ∈ s, Hform (g i) v := by
    intro s g v
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : Hform 0 v = 0 := by simpa using hH_smul₁ 0 0 v
      simp [h0]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hH_add₁, ih]
  have hH_sum₂ : ∀ (s : Finset (Fin f)) (u : V) (g : Fin f → V),
      Hform u (∑ i ∈ s, g i) = ∑ i ∈ s, Hform u (g i) := by
    intro s u g
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : Hform u 0 = 0 := by simpa using hH_smul₂ 0 u 0
      simp [h0]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hH_add₂, ih]
  have hφW_H : ∀ x y : W, Hform (φW x) (φW y) = hermitianPair σR x y := fun x y ↦ by
    have hrepr : ∀ z : W, φW z = ∑ i, z i • bV i := fun z ↦ bV.equivFun_symm_apply z
    rw [hrepr x, hrepr y, hH_sum₁]
    simp only [hH_sum₂, hH_smul₁, hH_smul₂, hbV]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hφW_ω : ∀ x y : W,
      stdSympForm r F (φW x) (φW y) = Algebra.trace F K (η * hermitianPair σR x y) := fun x y ↦ by
    rw [← hφW_H]
    have hηH : η * Hform (φW x) (φW y) = β (φW x) (φW y) := by
      dsimp only [Hform]; rw [← mul_assoc, mul_inv_cancel₀ hη_ne, one_mul]
    rw [hηH]
    have h1 := hβ_spec (φW x) (φW y) 1
    simpa using h1.symm
  let P : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F :=
    Matrix.of fun i j ↦ φW (bW j) i
  have hP_mulVec : ∀ x : W, P *ᵥ bW.repr x = φW x := fun x ↦ by
    conv_rhs => rw [← bW.sum_repr x]
    rw [map_sum]; ext i
    rw [Finset.sum_apply]
    simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : φW ((bW.repr x) j • bW j) = (bW.repr x) j • φW (bW j) :=
      (φW.toLinearMap.restrictScalars F).map_smul ((bW.repr x) j) (bW j)
    rw [hs, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hP_symp : P ∈ symplecticGroup (Fin r) F := by
    rw [SymplecticGroup.mem_iff']
    ext i j
    have h1 := hφW_ω (bW i) (bW j)
    rw [← hωW_repr, ← hP_mulVec (bW i), ← hP_mulVec (bW j)] at h1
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
  have hU_K : ∀ (a : K) (x : V), U *ᵥ (a • x) = a • (U *ᵥ x) := fun a x ↦ by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [← AdjoinRoot.aeval_eq q]
    have hU_α : ∀ z : V, U *ᵥ (α • z) = α • (U *ᵥ z) := fun z ↦ by
      rw [hα_smul, hα_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm_SU.symm.eq]
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => rw [map_add, add_smul, add_smul, Matrix.mulVec_add, ih₁, ih₂]
    | monomial m b =>
      rw [Polynomial.aeval_monomial, mul_smul, mul_smul, algebraMap_smul K,
        algebraMap_smul K, Matrix.mulVec_smul]
      congr 1
      induction m with
      | zero => simp
      | succ m ihm => rw [pow_succ', mul_smul, mul_smul, hU_α, ihm]
  let fU : V →ₗ[K] V :=
    { toFun := fun x ↦ U *ᵥ x
      map_add' := Matrix.mulVec_add U
      map_smul' := hU_K }
  let UKmat : _root_.Matrix (Fin f) (Fin f) K := LinearMap.toMatrix bV bV fU
  have hU_gsp1 : IsGSpMatrix r 1 U := by
    have hSU := isGSpMatrix_iff.mp hAgsp
    rw [hAU, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᵀ Sᵀ,
      Matrix.mul_assoc Uᵀ (Sᵀ * _root_.Matrix.J _ F) S, isGSpMatrix_iff.mp hSgsp,
      Matrix.mul_smul, Matrix.smul_mul] at hSU
    rw [isGSpMatrix_iff]
    simpa [smul_smul, inv_mul_cancel₀ hγ] using congrArg (γ⁻¹ • ·) hSU
  have hU_H : ∀ x y : V, Hform (fU x) (fU y) = Hform x y := fun x y ↦ by
    dsimp only [Hform]; congr 1
    exact (hβ_uniq fun a ↦ by
      change Algebra.trace F K (a * β x y) = stdSympForm r F (a • (U *ᵥ x)) (U *ᵥ y)
      rw [hβ_spec, ← hU_K, stdSympForm_gsp hU_gsp1, one_mul]).symm
  have hUK_unitary_eq : conjTransposeMap σR UKmat * UKmat = 1 := by
    have hform : ∀ x y : W,
        hermitianPair σR (UKmat *ᵥ x) (UKmat *ᵥ y) = hermitianPair σR x y := by
      intro x y
      have hmul : ∀ z : W, φW (UKmat *ᵥ z) = fU (φW z) := fun z ↦ by
        have := LinearMap.toMatrix_mulVec_repr bV bV fU (φW z)
        have h1 : bV.repr (φW z) = Finsupp.equivFunOnFinite.symm z := by
          ext i; exact congrFun (bV.equivFun.apply_symm_apply z) i
        rw [h1] at this
        have h2 : UKmat *ᵥ z = bV.repr (fU (φW z)) := by simpa [UKmat] using this
        rw [h2]
        exact bV.equivFun.symm_apply_apply (fU (φW z))
      rw [← hφW_H, hmul, hmul, hU_H, hφW_H]
    ext i j
    have h := hform (Pi.single j 1) (Pi.single i 1)
    rw [hhp_mulVec] at h
    have hL : ∑ a : Fin f, ∑ b : Fin f,
          (Pi.single j (1 : K) : Fin f → K) a * (conjTransposeMap σR UKmat * UKmat) b a *
            σR ((Pi.single i (1 : K) : Fin f → K) b) =
        (conjTransposeMap σR UKmat * UKmat) i j := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      · intro a _ haj; simp [Pi.single_eq_of_ne haj]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hR : hermitianPair σR (Pi.single j (1 : K)) (Pi.single i (1 : K)) =
        (1 : _root_.Matrix (Fin f) (Fin f) K) i j := by
      simp only [hermitianPair_eq_sum, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro a _ haj; simp [Pi.single_eq_of_ne haj]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    exact hL.symm.trans (h.trans hR)
  have hUK_unit : IsUnit UKmat := by
    have hdet : (conjTransposeMap σR UKmat).det * UKmat.det = 1 := by
      rw [← Matrix.det_mul, hUK_unitary_eq, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det UKmat).mpr
      (isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hdet⟩)
  have hUK_nil : IsNilpotent (UKmat - 1) := by
    obtain ⟨k, hk⟩ := hU_nil
    refine ⟨k, ?_⟩
    let gU : Module.End K V := fU - 1
    have hsub : UKmat - 1 = LinearMap.toMatrixAlgEquiv bV gU := by
      dsimp only [gU]; rw [map_sub, map_one]; rfl
    rw [hsub, ← map_pow]
    have hfpow : gU ^ k = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      have hpow : ∀ t : ℕ, (gU ^ t) x = (U - 1) ^ t *ᵥ x := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, iht]
          change U *ᵥ ((U - 1) ^ t *ᵥ x) - (U - 1) ^ t *ᵥ x = _
          rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [hpow k, hk, Matrix.zero_mulVec]; rfl
    rw [hfpow, map_zero]
  let UK_el : UnipU := ⟨⟨hUK_unit.unit, mem_unitaryGroup_iff.mpr (by
    rw [hUK_unit.unit_spec]; exact hUK_unitary_eq)⟩, by
    change IsNilpotent (hUK_unit.unit.1 - 1)
    rw [hUK_unit.unit_spec]; exact hUK_nil⟩
  have hUK_val : UK_el.1.1.1 = UKmat := hUK_unit.unit_spec
  refine ⟨gP, UK_el, ?_⟩
  have hA_phi : ∀ w : W, A *ᵥ φW w = φW ((α • UKmat) *ᵥ w) := fun w ↦ by
    have hmul : φW (UKmat *ᵥ w) = fU (φW w) := by
      have := LinearMap.toMatrix_mulVec_repr bV bV fU (φW w)
      have h1 : bV.repr (φW w) = Finsupp.equivFunOnFinite.symm w := by
        ext i; exact congrFun (bV.equivFun.apply_symm_apply w) i
      rw [h1] at this
      have h2 : UKmat *ᵥ w = bV.repr (fU (φW w)) := by simpa [UKmat] using this
      rw [h2]
      exact bV.equivFun.symm_apply_apply (fU (φW w))
    rw [Matrix.smul_mulVec, map_smul, hmul, hα_smul]
    change A *ᵥ φW w = S *ᵥ (U *ᵥ φW w)
    rw [Matrix.mulVec_mulVec, ← hAU]
  ext i j
  have h1 := congrFun (hA_phi (bW j)) i
  have hL : (A * P) i j = (A *ᵥ φW (bW j)) i := by
    simp [Matrix.mul_apply, P, Matrix.mulVec, dotProduct]
  have hR : (P * LinearMap.toMatrix bW bW
      ((Matrix.toLin' (α • UK_el.1.1.1)).restrictScalars F)) i j =
      (φW ((α • UKmat) *ᵥ bW j)) i := by
    rw [← hP_mulVec]
    have hrepr := LinearMap.toMatrix_mulVec_repr bW bW
      ((Matrix.toLin' (α • UKmat)).restrictScalars F) (bW j)
    change (P * LinearMap.toMatrix bW bW
        ((Matrix.toLin' (α • UK_el.1.1.1)).restrictScalars F)) i j =
      (P *ᵥ bW.repr ((Matrix.toLin' (α • UKmat)).restrictScalars F (bW j))) i
    rw [← hrepr, hUK_val]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  exact hL.trans (h1.trans hR.symm)

/-- **Type 2 primary bound**: if $s \in F[X]$ is monic irreducible $\gamma$-self-dual of degree
$2c$ ($c \ge 1$) with $s \nmid X^2 - \gamma$ over a finite field $F$ with $(2 : F) \ne 0$, then
for every $f \in \mathbb{N}$ with $r = cf$,
$$(|F| - 1)^{cf} \cdot \#\{A \in \mathrm{GSp}(2cf, F)^\gamma \mid \chi_A = s^f\}
  \le \#\mathrm{Sp}(2cf, F).$$ -/
theorem card_isGSpMatrix_charpoly_selfDual_unitary_pow_le {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) {γ : F} (hγ : γ ≠ 0) {s : F[X]} (hmon : s.Monic) (hirr : Irreducible s)
    (hs0 : s.coeff 0 ≠ 0) (hself : gammaDual γ s = s)
    (hne_dvd : ¬(s ∣ X ^ 2 - Polynomial.C γ)) {c : ℕ} (hdeg : s.natDegree = 2 * c) (f : ℕ) :
    (Fintype.card F - 1) ^ (c * f) *
        Nat.card {A : _root_.Matrix (Fin (c * f) ⊕ Fin (c * f)) (Fin (c * f) ⊕ Fin (c * f)) F //
          IsGSpMatrix (c * f) γ A ∧ A.charpoly = s ^ f} ≤
      Nat.card (symplecticGroup (Fin (c * f)) F) := by
  classical
  set r := c * f
  have hsep : IsCoprime s (Polynomial.derivative s) :=
    separable_of_monic_irreducible_of_finite hmon hirr
  have : Fact (Irreducible s) := ⟨hirr⟩
  let K := AdjoinRoot s
  let α : K := AdjoinRoot.root s
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have : FiniteDimensional F K := pb.finite
  have : Finite K := Module.finite_of_finite F
  have : Fintype K := Fintype.ofFinite K
  have : Algebra.IsSeparable F K := inferInstance
  have h2K : (2 : K) ≠ 0 := fun h ↦
    h2 ((algebraMap F K).injective (by rw [map_ofNat, map_zero]; exact h))
  obtain ⟨hα_s, hα_ne'⟩ := adjoinRoot_root_aeval_and_ne_zero hs0
  have hα_ne : α ≠ 0 := hα_ne'
  obtain ⟨σ, hσ_α, hσ_invol⟩ := exists_selfDualInvolution hγ hmon hirr hs0 hself
  have hσ_ne : σ ≠ AlgEquiv.refl := by
    intro hEq
    have h1 : σ α = α := congrArg (fun f : K ≃ₐ[F] K ↦ f α) hEq
    rw [hσ_α] at h1
    have hsq : α ^ 2 = algebraMap F K γ := by
      have := congrArg (· * α) h1
      rw [mul_assoc, inv_mul_cancel₀ hα_ne, mul_one, ← sq] at this
      exact this.symm
    have hmk : AdjoinRoot.mk s (X ^ 2 - Polynomial.C γ) = 0 := by
      have hroot : Polynomial.aeval α (X ^ 2 - Polynomial.C γ) = 0 := by simp [hsq]
      rwa [AdjoinRoot.aeval_eq] at hroot
    exact hne_dvd (AdjoinRoot.mk_eq_zero.mp hmk)
  obtain ⟨c', η, hc'_pos, hdimK, hη_ne, hση, hcard_K, hσ_pow⟩ :=
    exists_involution_eq_pow_of_ne_id h2 σ hσ_invol hσ_ne
  have hc_eq : c' = c := by
    have h1 : Module.finrank F K = 2 * c := by
      rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin, AdjoinRoot.powerBasis_dim, hdeg]
    rw [hdimK] at h1
    omega
  rw [hc_eq] at hc'_pos hdimK hcard_K hσ_pow
  set Q : ℕ := Fintype.card F ^ c
  let σR : K ≃+* K := σ.toRingEquiv
  have hσR_apply : ∀ x : K, σR x = σ x := fun _ ↦ rfl
  have hσR_pow : ∀ x : K, σR x = x ^ Q := hσ_pow
  -- Model space `W = Fin f → K` with alternating `F`-form `ωW x y = Tr(η * hermitianPair σR x y)`.
  let W := Fin f → K
  let ωW : W →ₗ[F] W →ₗ[F] F :=
    { toFun := fun x ↦
        { toFun := fun y ↦ Algebra.trace F K (η * hermitianPair σR x y)
          map_add' := fun y₁ y₂ ↦ by
            have hadd : hermitianPair σR x (y₁ + y₂) =
                hermitianPair σR x y₁ + hermitianPair σR x y₂ := by
              simp only [hermitianPair_eq_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              change x i * σR (y₁ i + y₂ i) = _
              rw [map_add, mul_add]
            rw [hadd, mul_add, map_add]
          map_smul' := fun a y ↦ by
            have hsmul : hermitianPair σR x (a • y) =
                algebraMap F K a * hermitianPair σR x y := by
              simp only [hermitianPair_eq_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              change x i * σR (a • y i) = _
              rw [Algebra.smul_def, map_mul, hσR_apply, σ.commutes]; ring
            rw [hsmul, ← mul_assoc, mul_comm η, mul_assoc, ← Algebra.smul_def, map_smul,
              RingHom.id_apply] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        change Algebra.trace F K (η * hermitianPair σR (x₁ + x₂) y) =
          Algebra.trace F K (η * hermitianPair σR x₁ y) +
            Algebra.trace F K (η * hermitianPair σR x₂ y)
        have hadd : hermitianPair σR (x₁ + x₂) y =
            hermitianPair σR x₁ y + hermitianPair σR x₂ y := by
          simp only [hermitianPair_eq_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (x₁ i + x₂ i) * σR (y i) = _
          rw [add_mul]
        rw [hadd, mul_add, map_add]
      map_smul' := fun a x ↦ LinearMap.ext fun y ↦ by
        change Algebra.trace F K (η * hermitianPair σR (a • x) y) =
          a • Algebra.trace F K (η * hermitianPair σR x y)
        have hsmul : hermitianPair σR (a • x) y =
            algebraMap F K a * hermitianPair σR x y := by
          simp only [hermitianPair_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (a • x i) * σR (y i) = _
          rw [Algebra.smul_def, mul_assoc]
        rw [hsmul, ← mul_assoc, mul_comm η, mul_assoc, ← Algebra.smul_def, map_smul] }
  have hωW_alt : ∀ x : W, ωW x x = 0 := fun x ↦ by
    change Algebra.trace F K (η * hermitianPair σR x x) = 0
    have hσ_hp : σ (hermitianPair σR x x) = hermitianPair σR x x := by
      simp only [hermitianPair_eq_sum, map_sum, map_mul, hσR_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hσ_invol (x i), mul_comm]
    have htr_neg : Algebra.trace F K (η * hermitianPair σR x x) =
        -Algebra.trace F K (η * hermitianPair σR x x) := by
      calc Algebra.trace F K (η * hermitianPair σR x x)
          = Algebra.trace F K (σ (η * hermitianPair σR x x)) :=
            (trace_algEquiv_apply σ _).symm
        _ = Algebra.trace F K (-(η * hermitianPair σR x x)) := by
            rw [map_mul, hση, hσ_hp, neg_mul]
        _ = -Algebra.trace F K (η * hermitianPair σR x x) := map_neg _ _
    have h2z : (2 : F) * Algebra.trace F K (η * hermitianPair σR x x) = 0 := by
      linear_combination htr_neg
    exact (mul_eq_zero.mp h2z).resolve_left h2
  have hωW_nd : ∀ x : W, (∀ y : W, ωW x y = 0) → x = 0 := fun x hx ↦ by
    ext i
    have htr : ∀ c : K, Algebra.trace F K (c * (η * x i)) = 0 := fun c ↦ by
      have h1 := hx (Pi.single i (σ c))
      simp only [ωW, LinearMap.coe_mk, AddHom.coe_mk, hermitianPair_eq_sum] at h1
      have hsum : ∑ j : Fin f, x j * σR ((Pi.single i (σ c) : Fin f → K) j) = x i * c := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, hσR_apply, hσ_invol]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hsum] at h1
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1
    have hηx : η * x i = 0 := by
      have hmem : η * x i ∈ LinearMap.ker (Algebra.traceForm F K) :=
        LinearMap.mem_ker.mpr (LinearMap.ext fun c ↦ by
          rw [Algebra.traceForm_apply, mul_comm]; exact htr c)
      rw [(traceForm_nondegenerate F K).ker_eq_bot] at hmem
      exact hmem
    exact (mul_eq_zero.mp hηx).resolve_left hη_ne
  have : FiniteDimensional F W := Module.Finite.trans K W
  obtain ⟨mW, bW', hdimW, hbW'⟩ := exists_symplectic_basis_of_alternating ωW hωW_alt hωW_nd
  have hmW : mW = r := by
    have hmul := Module.finrank_mul_finrank F K W
    rw [hdimK, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdimW, mul_assoc] at hmul
    change 2 * r = 2 * mW at hmul
    omega
  subst hmW
  let bW : Module.Basis (Fin r ⊕ Fin r) F W := bW'
  have hωW_repr : ∀ x y : W, stdSympForm r F (bW.repr x) (bW.repr y) = ωW x y := by
    intro x y
    conv_rhs => rw [← bW.sum_repr x, ← bW.sum_repr y]
    dsimp only [bW]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbW']
    simp only [stdSympForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let G := symplecticGroup (Fin r) F
  let UK := UnitaryGroup (Fin f) σR
  let UnipU := {U : UK // IsNilpotent (U.1.1 - 1)}
  let X := {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F //
      IsGSpMatrix r γ A ∧ A.charpoly = s ^ f}
  let toFMat : _root_.Matrix (Fin f) (Fin f) K →ₐ[F]
      _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F :=
    { toFun := fun M ↦ LinearMap.toMatrix bW bW ((Matrix.toLin' M).restrictScalars F)
      map_one' := by
        have : ((Matrix.toLin' (1 : _root_.Matrix (Fin f) (Fin f) K)).restrictScalars F) =
            LinearMap.id := LinearMap.ext fun x ↦ Matrix.one_mulVec x
        rw [this, LinearMap.toMatrix_id]
      map_mul' := fun M₁ M₂ ↦ by
        have : ((Matrix.toLin' (M₁ * M₂)).restrictScalars F) =
            ((Matrix.toLin' M₁).restrictScalars F).comp ((Matrix.toLin' M₂).restrictScalars F) :=
          LinearMap.ext fun x ↦ (Matrix.mulVec_mulVec x M₁ M₂).symm
        rw [this, LinearMap.toMatrix_comp bW bW bW]
      map_zero' := by
        have : ((Matrix.toLin' (0 : _root_.Matrix (Fin f) (Fin f) K)).restrictScalars F) = 0 :=
          LinearMap.ext fun x ↦ Matrix.zero_mulVec x
        rw [this, map_zero]
      map_add' := fun M₁ M₂ ↦ by
        have : ((Matrix.toLin' (M₁ + M₂)).restrictScalars F) =
            (Matrix.toLin' M₁).restrictScalars F + (Matrix.toLin' M₂).restrictScalars F :=
          LinearMap.ext fun x ↦ Matrix.add_mulVec M₁ M₂ x
        rw [this, map_add]
      commutes' := fun a ↦ by
        have : ((Matrix.toLin' (algebraMap F _ a)).restrictScalars F) =
            a • (LinearMap.id : W →ₗ[F] W) := LinearMap.ext fun x ↦ by
          change (algebraMap F (_root_.Matrix _ _ K) a *ᵥ x) = a • x
          rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [this, map_smul, LinearMap.toMatrix_id, Algebra.algebraMap_eq_smul_one] }
  have htoFMat_inj : Function.Injective toFMat := by
    intro M₁ M₂ hEq
    have hlin := (LinearMap.toMatrix bW bW).injective hEq
    ext i j
    have := congrFun (LinearMap.congr_fun hlin (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hhp_mulVec : ∀ (M : _root_.Matrix (Fin f) (Fin f) K) (x y : W),
      hermitianPair σR (M *ᵥ x) (M *ᵥ y) =
        ∑ j : Fin f, ∑ k : Fin f, x j * (conjTransposeMap σR M * M) k j * σR (y k) := by
    intro M x y
    simp only [hermitianPair_eq_sum, Matrix.mulVec, dotProduct, map_sum, map_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_apply, conjTransposeMap_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have htoFMat_gsp : ∀ (M : _root_.Matrix (Fin f) (Fin f) K) (μ : F),
      conjTransposeMap σR M * M = algebraMap F K μ • 1 →
      IsGSpMatrix r μ (toFMat M) := by
    intro M μ hM
    have hmul : ∀ x : W, toFMat M *ᵥ bW.repr x = bW.repr (M *ᵥ x) := fun x ↦
      LinearMap.toMatrix_mulVec_repr bW bW ((Matrix.toLin' M).restrictScalars F) x
    have hω_M : ∀ x y : W,
        stdSympForm r F (toFMat M *ᵥ bW.repr x) (toFMat M *ᵥ bW.repr y) =
          μ * stdSympForm r F (bW.repr x) (bW.repr y) := by
      intro x y
      rw [hmul, hmul, hωW_repr, hωW_repr]
      change Algebra.trace F K (η * hermitianPair σR (M *ᵥ x) (M *ᵥ y)) =
        μ * Algebra.trace F K (η * hermitianPair σR x y)
      rw [hhp_mulVec, hM]
      have hsum : ∑ j : Fin f, ∑ k : Fin f,
            x j * ((algebraMap F K μ • (1 : _root_.Matrix (Fin f) (Fin f) K)) k j) * σR (y k) =
          algebraMap F K μ * hermitianPair σR x y := by
        rw [hermitianPair_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro k _ hkj; simp [hkj]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      rw [hsum, ← mul_assoc, mul_comm η, mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
    ext i j
    have h := hω_M (bW i) (bW j)
    simp only [Module.Basis.repr_self, stdSympForm_apply] at h
    have hL : dotProduct (toFMat M *ᵥ Finsupp.single i (1 : F))
        (_root_.Matrix.J (Fin r) F *ᵥ (toFMat M *ᵥ Finsupp.single j 1)) =
        ((toFMat M)ᵀ * _root_.Matrix.J (Fin r) F * toFMat M) i j := by
      conv_lhs => rw [← Matrix.transpose_transpose (toFMat M), Matrix.mulVec_transpose]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.transpose_transpose]
      simp [dotProduct, Matrix.mulVec, Finsupp.single_apply]
    have hR : μ * dotProduct (Finsupp.single i (1 : F))
        (_root_.Matrix.J (Fin r) F *ᵥ Finsupp.single j 1) =
        (μ • _root_.Matrix.J (Fin r) F) i j := by
      simp [dotProduct, Matrix.mulVec, Finsupp.single_apply]
    exact hL.symm.trans (h.trans hR)
  let M0 : UnipU → _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F :=
    fun U ↦ toFMat (α • U.1.1.1)
  have hM0_gsp : ∀ U : UnipU, IsGSpMatrix r γ (M0 U) := fun U ↦ by
    apply htoFMat_gsp
    have hct : conjTransposeMap σR (α • U.1.1.1) = σR α • conjTransposeMap σR U.1.1.1 := by
      ext i j; simp [conjTransposeMap_apply]
    rw [hct, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mem_unitaryGroup_iff.mp U.1.2, hσR_apply,
      hσ_α, mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]
  have hM0_char : ∀ U : UnipU, (M0 U).charpoly = s ^ f := fun U ↦ by
    have hnil_K : IsNilpotent (Polynomial.aeval (α • U.1.1.1) s) := by
      have hdecomp : α • U.1.1.1 = α • (1 : _root_.Matrix _ _ K) + α • (U.1.1.1 - 1) := by
        rw [smul_sub, add_sub_cancel]
      rw [hdecomp]
      apply isNilpotent_aeval_smul_add_of_isNilpotent hα_s
      obtain ⟨k, hk⟩ := U.2
      exact ⟨k, by rw [smul_pow, hk, smul_zero]⟩
    obtain ⟨k, hk⟩ := hnil_K
    have hMk : Polynomial.aeval (M0 U) (s ^ k) = 0 := by
      dsimp only [M0]; rw [Polynomial.aeval_algHom_apply, map_pow, hk, map_zero]
    exact charpoly_eq_pow_of_aeval_pow_eq_zero hmon hirr hMk
      (by rw [hdeg, Fintype.card_sum, Fintype.card_fin]; dsimp only [r]; ring)
  let embU : UK →* G :=
    { toFun := fun C ↦ ⟨toFMat C.1.1,
        isGSpMatrix_one_iff_mem_symplecticGroup.mp (htoFMat_gsp C.1.1 1 (by
          rw [map_one, one_smul]; exact mem_unitaryGroup_iff.mp C.2))⟩
      map_one' := Subtype.ext (map_one toFMat)
      map_mul' := fun C₁ C₂ ↦ Subtype.ext (map_mul toFMat C₁.1.1 C₂.1.1) }
  have hemb_inj : Function.Injective embU := fun C₁ C₂ hEq ↦
    Subtype.ext (Units.ext (htoFMat_inj (congrArg Subtype.val hEq)))
  let H : Subgroup G := embU.range
  have hH_card : Nat.card H = Nat.card UK :=
    (Nat.card_congr (Equiv.ofInjective embU hemb_inj)).symm
  let eH : H ≃ UK := (Equiv.ofInjective embU hemb_inj).symm
  have heH_spec : ∀ h : H, h.1 = embU (eH h) := fun h ↦
    (congrArg Subtype.val ((Equiv.ofInjective embU hemb_inj).apply_symm_apply h)).symm
  have heH_inv : ∀ h : H, eH h⁻¹ = (eH h)⁻¹ := fun h ↦ by
    apply hemb_inj; rw [← heH_spec h⁻¹, map_inv, ← heH_spec h]; rfl
  let act : H → UnipU → UnipU := fun h U ↦
    let C := eH h
    ⟨C * U.1 * C⁻¹, by
      have hsub : (C * U.1 * C⁻¹ : UK).1.1 - 1 =
          C.1.1 * (U.1.1.1 - 1) * (C.1⁻¹ : GL (Fin f) K).1 := by
        change C.1.1 * U.1.1.1 * (C.1⁻¹ : GL (Fin f) K).1 - 1 = _
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
      rw [hsub]
      exact isNilpotent_unit_conj C.1 U.2⟩
  let ψ : G × UnipU → X := fun ⟨g, U⟩ ↦
    ⟨g.1 * M0 U * (g⁻¹).1,
      by
        have hg : IsGSpMatrix r 1 g.1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr g.2
        have hgi : IsGSpMatrix r 1 (g⁻¹).1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr (g⁻¹).2
        simpa using (hg.mul (hM0_gsp U)).mul hgi,
      by
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
        have h1 : ((g⁻¹).1 : _root_.Matrix _ _ F) * g.1 = 1 :=
          congrArg (fun x : G ↦ x.1) (inv_mul_cancel g)
        rw [h1, Matrix.one_mul, hM0_char U]⟩
  have hinv : ∀ (g : G) (U : UnipU) (h : H), ψ (g * h.1, act h⁻¹ U) = ψ (g, U) := by
    intro g U h
    apply Subtype.ext
    dsimp only [ψ, act, M0]
    rw [heH_inv h, inv_inv]
    set C := eH h
    have hgh : ((g * h.1 : G).1 : _root_.Matrix _ _ F) = g.1 * toFMat C.1.1 := by
      rw [heH_spec h]; rfl
    have hghi : (((g * h.1)⁻¹ : G).1 : _root_.Matrix _ _ F) =
        toFMat (C.1⁻¹ : GL (Fin f) K).1 * (g⁻¹).1 := by
      rw [_root_.mul_inv_rev, heH_spec h, ← map_inv]; rfl
    have hconj : toFMat C.1.1 * toFMat (α • (C⁻¹ * U.1 * C).1.1) *
        toFMat (C.1⁻¹ : GL (Fin f) K).1 = toFMat (α • U.1.1.1) := by
      rw [← map_mul, ← map_mul]; congr 1
      change C.1.1 * (α • ((C.1⁻¹ : GL (Fin f) K).1 * U.1.1.1 * C.1.1)) *
        (C.1⁻¹ : GL (Fin f) K).1 = α • U.1.1.1
      rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
      calc C.1.1 * ((C.1⁻¹ : GL (Fin f) K).1 * U.1.1.1 * C.1.1) * (C.1⁻¹ : GL (Fin f) K).1
          = (C.1.1 * (C.1⁻¹ : GL (Fin f) K).1) * U.1.1.1 *
              (C.1.1 * (C.1⁻¹ : GL (Fin f) K).1) := by simp only [Matrix.mul_assoc]
        _ = U.1.1.1 := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
    rw [hgh, hghi]
    calc g.1 * toFMat C.1.1 * toFMat (α • (C⁻¹ * U.1 * C).1.1) *
          (toFMat (C.1⁻¹ : GL (Fin f) K).1 * (g⁻¹).1)
        = g.1 * (toFMat C.1.1 * toFMat (α • (C⁻¹ * U.1 * C).1.1) *
            toFMat (C.1⁻¹ : GL (Fin f) K).1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = g.1 * toFMat (α • U.1.1.1) * (g⁻¹).1 := by rw [hconj]
  let S0 := toFMat (α • (1 : _root_.Matrix (Fin f) (Fin f) K))
  have hS0_spec : ∀ U : UnipU,
      Commute (M0 U) S0 ∧ Polynomial.aeval S0 s = 0 ∧ IsNilpotent (M0 U - S0) := fun U ↦ by
    have hcomm : Commute (M0 U) S0 := by
      change toFMat (α • U.1.1.1) * toFMat (α • 1) = toFMat (α • 1) * toFMat (α • U.1.1.1)
      rw [← map_mul, ← map_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    have hS0_s : Polynomial.aeval S0 s = 0 := by
      dsimp only [S0]; rw [Polynomial.aeval_algHom_apply]
      have h1 : ∀ q : F[X], Polynomial.aeval (α • (1 : _root_.Matrix (Fin f) (Fin f) K)) q =
          Polynomial.aeval α q • (1 : _root_.Matrix (Fin f) (Fin f) K) := fun q ↦ by
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, add_smul, ih₁, ih₂]
        | monomial m a =>
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
            smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul, mul_smul, algebraMap_smul K]
      rw [h1 s, hα_s, zero_smul, map_zero]
    have hnil : IsNilpotent (M0 U - S0) := by
      dsimp only [M0, S0]; rw [← map_sub, ← smul_sub]
      obtain ⟨k, hk⟩ := U.2
      exact ⟨k, by rw [← map_pow, smul_pow, hk, smul_zero, map_zero]⟩
    exact ⟨hcomm, hS0_s, hnil⟩
  have huniq : ∀ {g₁ g₂ : G} {U₁ U₂ : UnipU}, ψ (g₁, U₁) = ψ (g₂, U₂) →
      ∃ h : H, g₂ = g₁ * h.1 ∧ U₂ = act h⁻¹ U₁ := by
    intro g₁ g₂ U₁ U₂ hEq
    have hmat : g₁.1 * M0 U₁ * (g₁⁻¹).1 = g₂.1 * M0 U₂ * (g₂⁻¹).1 := congrArg Subtype.val hEq
    let k : G := g₁⁻¹ * g₂
    have hk_comm : k.1 * M0 U₂ = M0 U₁ * k.1 := by
      have hk1 : (k.1 : _root_.Matrix _ _ F) = (g₁⁻¹).1 * g₂.1 := rfl
      have h1 : (g₁⁻¹).1 * g₁.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel g₁)
      have h2 : (g₂⁻¹).1 * g₂.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel g₂)
      calc k.1 * M0 U₂
          = (g₁⁻¹).1 * (g₂.1 * M0 U₂ * (g₂⁻¹).1) * g₂.1 := by
            rw [hk1]
            calc (g₁⁻¹).1 * g₂.1 * M0 U₂
                = (g₁⁻¹).1 * g₂.1 * M0 U₂ * ((g₂⁻¹).1 * g₂.1) := by rw [h2, Matrix.mul_one]
              _ = (g₁⁻¹).1 * (g₂.1 * M0 U₂ * (g₂⁻¹).1) * g₂.1 := by simp only [Matrix.mul_assoc]
        _ = (g₁⁻¹).1 * (g₁.1 * M0 U₁ * (g₁⁻¹).1) * g₂.1 := by rw [hmat]
        _ = M0 U₁ * k.1 := by
            rw [hk1]
            calc (g₁⁻¹).1 * (g₁.1 * M0 U₁ * (g₁⁻¹).1) * g₂.1
                = ((g₁⁻¹).1 * g₁.1) * M0 U₁ * ((g₁⁻¹).1 * g₂.1) := by simp only [Matrix.mul_assoc]
              _ = M0 U₁ * ((g₁⁻¹).1 * g₂.1) := by rw [h1, Matrix.one_mul]
    have hk_S0 : k.1 * S0 = S0 * k.1 := by
      let uk : (_root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F)ˣ :=
        ⟨k.1, (k⁻¹).1, congrArg (fun x : G ↦ x.1) (mul_inv_cancel k),
          congrArg (fun x : G ↦ x.1) (inv_mul_cancel k)⟩
      have hki : (k⁻¹).1 * k.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel k)
      have hki' : k.1 * (k⁻¹).1 = 1 := congrArg (fun x : G ↦ x.1) (mul_inv_cancel k)
      let S' := uk.1 * S0 * (uk⁻¹ : _).1
      have hk_inv : M0 U₂ * (k⁻¹).1 = (k⁻¹).1 * M0 U₁ := by
        calc M0 U₂ * (k⁻¹).1 = ((k⁻¹).1 * k.1) * M0 U₂ * (k⁻¹).1 := by rw [hki, Matrix.one_mul]
          _ = (k⁻¹).1 * (M0 U₁ * k.1) * (k⁻¹).1 := by rw [← hk_comm]; simp only [Matrix.mul_assoc]
          _ = (k⁻¹).1 * M0 U₁ := by simp only [Matrix.mul_assoc, hki', Matrix.mul_one]
      have hcomm1 : Commute (M0 U₁) S' := by
        change M0 U₁ * (k.1 * S0 * (k⁻¹).1) = (k.1 * S0 * (k⁻¹).1) * M0 U₁
        calc M0 U₁ * (k.1 * S0 * (k⁻¹).1)
            = (M0 U₁ * k.1) * S0 * (k⁻¹).1 := by simp only [Matrix.mul_assoc]
          _ = k.1 * (M0 U₂ * S0) * (k⁻¹).1 := by rw [← hk_comm]; simp only [Matrix.mul_assoc]
          _ = k.1 * (S0 * M0 U₂) * (k⁻¹).1 := by rw [(hS0_spec U₂).1.eq]
          _ = k.1 * S0 * (M0 U₂ * (k⁻¹).1) := by simp only [Matrix.mul_assoc]
          _ = (k.1 * S0 * (k⁻¹).1) * M0 U₁ := by rw [hk_inv]; simp only [Matrix.mul_assoc]
      obtain ⟨Q, hQ1, hQnil, _⟩ := exists_semisimple_nilpotent_decomp hsep
        (by rw [← hM0_char U₁]; exact Matrix.aeval_self_charpoly (M0 U₁))
      have hS0_eq_Q : S0 = Polynomial.aeval (M0 U₁) Q := by
        have hcomm_SQ := commute_aeval_right (hS0_spec U₁).1.symm Q
        have hnil_diff : IsNilpotent (S0 - Polynomial.aeval (M0 U₁) Q) := by
          have : S0 - Polynomial.aeval (M0 U₁) Q =
              (M0 U₁ - Polynomial.aeval (M0 U₁) Q) - (M0 U₁ - S0) := by abel
          rw [this]
          have hcomm_MN := commute_aeval_right (Commute.refl (M0 U₁)) Q
          exact ((Commute.refl _).sub_right (hS0_spec U₁).1).sub_left
            (hcomm_MN.symm.sub_right hcomm_SQ.symm) |>.isNilpotent_sub hQnil (hS0_spec U₁).2.2
        exact eq_of_aeval_eq_zero_of_commute_of_isNilpotent_sub hsep hcomm_SQ
          (hS0_spec U₁).2.1 hQ1 hnil_diff
      have hcomm_SS' : Commute S0 S' := by rw [hS0_eq_Q]; exact commute_aeval_left hcomm1 Q
      have hS'_s : Polynomial.aeval S' s = 0 := by
        rw [aeval_unit_conj uk S0 s, (hS0_spec U₁).2.1, Matrix.mul_zero, Matrix.zero_mul]
      have hdiff_S' : IsNilpotent (M0 U₁ - S') := by
        have hsub : M0 U₁ - S' = uk.1 * (M0 U₂ - S0) * (uk⁻¹ : _).1 := by
          change M0 U₁ - k.1 * S0 * (k⁻¹).1 = k.1 * (M0 U₂ - S0) * (k⁻¹).1
          rw [Matrix.mul_sub, Matrix.sub_mul, hk_comm]
          simp only [Matrix.mul_assoc, hki', Matrix.mul_one]
        rw [hsub]; exact isNilpotent_unit_conj uk (hS0_spec U₂).2.2
      have hSS'_nil : IsNilpotent (S0 - S') := by
        have : S0 - S' = (M0 U₁ - S') - (M0 U₁ - S0) := by abel
        rw [this]
        exact ((Commute.refl _).sub_right (hS0_spec U₁).1).sub_left
          (hcomm1.symm.sub_right hcomm_SS'.symm) |>.isNilpotent_sub hdiff_S' (hS0_spec U₁).2.2
      have hS_eq : S0 = S' :=
        eq_of_aeval_eq_zero_of_commute_of_isNilpotent_sub hsep hcomm_SS'
          (hS0_spec U₁).2.1 hS'_s hSS'_nil
      calc k.1 * S0 = S' * k.1 := by
            change k.1 * S0 = k.1 * S0 * (k⁻¹).1 * k.1
            simp only [Matrix.mul_assoc, hki, Matrix.mul_one]
        _ = S0 * k.1 := by rw [← hS_eq]
    let fkF : W →ₗ[F] W := (LinearMap.toMatrix bW bW).symm k.1
    have hfk_α : ∀ x : W, fkF (α • x) = α • fkF x := fun x ↦ by
      have hcomp : fkF.comp ((Matrix.toLin' (α • (1 : _root_.Matrix _ _ K))).restrictScalars F) =
          ((Matrix.toLin' (α • (1 : _root_.Matrix _ _ K))).restrictScalars F).comp fkF := by
        apply (LinearMap.toMatrix bW bW).injective
        rw [LinearMap.toMatrix_comp bW bW bW, LinearMap.toMatrix_comp bW bW bW,
          LinearEquiv.apply_symm_apply]
        exact hk_S0
      simpa [Matrix.smul_mulVec] using LinearMap.congr_fun hcomp x
    have hfk_K : ∀ (a : K) (x : W), fkF (a • x) = a • fkF x := fun a x ↦ by
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
      rw [← AdjoinRoot.aeval_eq q]
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => rw [map_add, add_smul, add_smul, map_add, ih₁, ih₂]
      | monomial m b =>
        rw [Polynomial.aeval_monomial, mul_smul, mul_smul, algebraMap_smul K,
          algebraMap_smul K, map_smul]
        congr 1
        induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ', mul_smul, mul_smul, hfk_α, ihm]
    let fk : W →ₗ[K] W :=
      { toFun := fkF
        map_add' := fkF.map_add
        map_smul' := hfk_K }
    let Cmat : _root_.Matrix (Fin f) (Fin f) K := LinearMap.toMatrix' fk
    have hCmat_eq : toFMat Cmat = k.1 := by
      have hlin : (Matrix.toLin' Cmat).restrictScalars F = fkF :=
        LinearMap.ext fun x ↦ LinearMap.toMatrix'_mulVec fk x
      change LinearMap.toMatrix bW bW ((Matrix.toLin' Cmat).restrictScalars F) = k.1
      rw [hlin]; exact (LinearMap.toMatrix bW bW).apply_symm_apply k.1
    have hω_fk : ∀ x y : W, ωW (fk x) (fk y) = ωW x y := fun x y ↦ by
      rw [← hωW_repr, ← hωW_repr]
      have hrepr : ∀ z : W, bW.repr (fk z) = k.1 *ᵥ bW.repr z := fun z ↦ by
        simpa [fk, fkF] using (LinearMap.toMatrix_mulVec_repr bW bW fkF z).symm
      rw [hrepr x, hrepr y]
      have hk1 : IsGSpMatrix r 1 k.1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr k.2
      rw [stdSympForm_gsp hk1, one_mul]
    have hCmat_hp : ∀ x y : W, hermitianPair σR (Cmat *ᵥ x) (Cmat *ᵥ y) = hermitianPair σR x y := by
      intro x y
      have hmul : ∀ z : W, Cmat *ᵥ z = fk z := fun z ↦ LinearMap.toMatrix'_mulVec fk z
      rw [hmul, hmul]
      apply sub_eq_zero.mp
      have htr : ∀ a : K, Algebra.trace F K
          (a * (η * (hermitianPair σR (fk x) (fk y) - hermitianPair σR x y))) = 0 := fun a ↦ by
        have h1 := hω_fk (a • x) y
        change Algebra.trace F K (η * hermitianPair σR (fk (a • x)) (fk y)) =
          Algebra.trace F K (η * hermitianPair σR (a • x) y) at h1
        rw [map_smul fk a x] at h1
        have hhp_smul : ∀ u v : W, hermitianPair σR (a • u) v = a * hermitianPair σR u v := by
          intro u v
          simp only [hermitianPair_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (a * u i) * σR (v i) = _
          ring
        rw [hhp_smul, hhp_smul] at h1
        have h2 : a * (η * (hermitianPair σR (fk x) (fk y) - hermitianPair σR x y)) =
            η * (a * hermitianPair σR (fk x) (fk y)) - η * (a * hermitianPair σR x y) := by ring
        rw [h2, map_sub, h1, sub_self]
      have hη0 : η * (hermitianPair σR (fk x) (fk y) - hermitianPair σR x y) = 0 := by
        have hmem : η * (hermitianPair σR (fk x) (fk y) - hermitianPair σR x y) ∈
            LinearMap.ker (Algebra.traceForm F K) :=
          LinearMap.mem_ker.mpr (LinearMap.ext fun a ↦ by
            rw [Algebra.traceForm_apply, mul_comm]; exact htr a)
        rw [(traceForm_nondegenerate F K).ker_eq_bot] at hmem
        exact hmem
      exact (mul_eq_zero.mp hη0).resolve_left hη_ne
    have hCmat_unitary_eq : conjTransposeMap σR Cmat * Cmat = 1 := by
      ext i j
      have h := hCmat_hp (Pi.single j 1) (Pi.single i 1)
      rw [hhp_mulVec] at h
      have hL : ∑ a : Fin f, ∑ b : Fin f,
            (Pi.single j (1 : K) : Fin f → K) a * (conjTransposeMap σR Cmat * Cmat) b a *
              σR ((Pi.single i (1 : K) : Fin f → K) b) =
          (conjTransposeMap σR Cmat * Cmat) i j := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        · intro a _ haj; simp [Pi.single_eq_of_ne haj]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      have hR : hermitianPair σR (Pi.single j (1 : K)) (Pi.single i (1 : K)) =
          (1 : _root_.Matrix (Fin f) (Fin f) K) i j := by
        simp only [hermitianPair_eq_sum, Matrix.one_apply]
        rw [Finset.sum_eq_single j]
        · by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        · intro a _ haj; simp [Pi.single_eq_of_ne haj]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      exact hL.symm.trans (h.trans hR)
    have hCmat_unit : IsUnit Cmat := by
      have hdet : (conjTransposeMap σR Cmat).det * Cmat.det = 1 := by
        rw [← Matrix.det_mul, hCmat_unitary_eq, Matrix.det_one]
      exact (Matrix.isUnit_iff_isUnit_det Cmat).mpr
        (isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hdet⟩)
    let C : UK := ⟨hCmat_unit.unit, mem_unitaryGroup_iff.mpr (by
      rw [hCmat_unit.unit_spec]; exact hCmat_unitary_eq)⟩
    have hC1 : C.1.1 = Cmat := hCmat_unit.unit_spec
    have hk_emb : embU C = k := Subtype.ext (by change toFMat C.1.1 = k.1; rw [hC1, hCmat_eq])
    let hH : H := ⟨k, ⟨C, hk_emb⟩⟩
    have heH_h : eH hH = C := by apply hemb_inj; rw [← heH_spec hH]; exact hk_emb.symm
    refine ⟨hH, by dsimp only [hH, k]; rw [mul_inv_cancel_left], ?_⟩
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    dsimp only [act]
    rw [heH_inv hH, inv_inv, heH_h]
    have hCU : C.1.1 * U₂.1.1.1 = U₁.1.1.1 * C.1.1 := by
      have h1 : toFMat (α • (C.1.1 * U₂.1.1.1)) = toFMat (α • (U₁.1.1.1 * C.1.1)) := by
        have hL : α • (C.1.1 * U₂.1.1.1) = C.1.1 * (α • U₂.1.1.1) := (Matrix.mul_smul _ _ _).symm
        have hR : α • (U₁.1.1.1 * C.1.1) = (α • U₁.1.1.1) * C.1.1 := (Matrix.smul_mul _ _ _).symm
        rw [hL, hR, map_mul, map_mul, hC1, hCmat_eq]; exact hk_comm
      simpa [smul_smul, inv_mul_cancel₀ hα_ne] using congrArg (α⁻¹ • ·) (htoFMat_inj h1)
    change U₂.1.1.1 = (C.1⁻¹ : GL (Fin f) K).1 * U₁.1.1.1 * C.1.1
    calc U₂.1.1.1 = ((C.1⁻¹ : GL (Fin f) K).1 * C.1.1) * U₂.1.1.1 := by
          rw [Units.inv_mul, Matrix.one_mul]
      _ = (C.1⁻¹ : GL (Fin f) K).1 * (C.1.1 * U₂.1.1.1) := by rw [Matrix.mul_assoc]
      _ = (C.1⁻¹ : GL (Fin f) K).1 * U₁.1.1.1 * C.1.1 := by rw [hCU, Matrix.mul_assoc]
  have hsurj : Function.Surjective ψ := by
    intro ⟨A, hAgsp, hAchar⟩
    obtain ⟨gP, UK_el, hAP⟩ := exists_unitary_normal_form h2 hγ hs0 hself hsep f σ hσ_α hσ_invol
      η hc'_pos hdimK hη_ne hση hcard_K hσ_pow bW hωW_repr hhp_mulVec hAgsp hAchar
    refine ⟨(gP, UK_el), Subtype.ext ?_⟩
    dsimp only [ψ]
    have hAP' : A * gP.1 = gP.1 * M0 UK_el := hAP
    have hgi : gP.1 * ((gP⁻¹).1 : _root_.Matrix _ _ F) = 1 :=
      congrArg (fun x : G ↦ x.1) (mul_inv_cancel gP)
    calc gP.1 * M0 UK_el * (gP⁻¹).1 = (A * gP.1) * (gP⁻¹).1 := by rw [← hAP']
      _ = A * (gP.1 * (gP⁻¹).1) := Matrix.mul_assoc _ _ _
      _ = A := by rw [hgi, Matrix.mul_one]
  -- Conclude via `natCard_mul_eq_of_free_orbit_fibers` and
  -- `card_sub_one_pow_mul_natCard_unitary_unipotent_le`.
  have hcount := natCard_mul_eq_of_free_orbit_fibers H act ψ hsurj hinv huniq
  rw [hH_card] at hcount
  have hUK_pos : 0 < Nat.card UK := Nat.card_pos
  have hunip_le := card_sub_one_pow_mul_natCard_unitary_unipotent_le hcard_K hσR_pow h2K f
  have hpow_le : (Fintype.card F - 1) ^ (c * f) ≤ (Q - 1) ^ f :=
    sub_one_pow_mul_le_pow_sub_one_pow Fintype.card_pos hc'_pos f
  have hmul_le : ((Fintype.card F - 1) ^ r * Nat.card X) * Nat.card UK ≤
      Nat.card G * Nat.card UK :=
    calc ((Fintype.card F - 1) ^ r * Nat.card X) * Nat.card UK
        = (Fintype.card F - 1) ^ r * (Nat.card X * Nat.card UK) := mul_assoc _ _ _
      _ = (Fintype.card F - 1) ^ r * (Nat.card G * Nat.card UnipU) := by rw [hcount]
      _ = Nat.card G * ((Fintype.card F - 1) ^ (c * f) * Nat.card UnipU) := by ring
      _ ≤ Nat.card G * ((Q - 1) ^ f * Nat.card UnipU) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
      _ ≤ Nat.card G * Nat.card UK := Nat.mul_le_mul_left _ hunip_le
  exact Nat.le_of_mul_le_mul_right hmul_le hUK_pos

end Type2

end PaperLib.Matrix
