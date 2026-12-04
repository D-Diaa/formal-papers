module

public import PaperLib.RingTheory.Almost.Projective.Basic
public import TauCeti.RingTheory.Almost.Projective.Presentation

import TauCeti.LinearAlgebra.Contraction

/-!
# Gabber–Ramero Bridge, Almost Finite Projective Permanence, and Linear Contraction

This module establishes the Gabber–Ramero bridge characterizing almost finite projective modules
(`TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective`) as modules that are both almost projective
and almost finitely generated (re-exporting `IsAlmostFiniteProjective.almostFP` from
`TauCeti.RingTheory.Almost.Projective.Presentation`), develops permanence properties (products,
tensor products, scalar base change, scalar towers, linear duals, and firmified duals),
characterizes almost finite projectivity via the linear dual-tensor contraction `dualTensorHom`,
and constructs the infinite-rank witness $\bigoplus_{k \in \mathbb{N}} V$.

## Main declarations

* `TauCeti.Almost.BasicSetup.isAlmostFiniteProjective_iff_isAlmostProjective_and_almostFG`,
  `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.isAlmostProjective`: Gabber–Ramero bridge.
* `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.prod`,
  `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.tensorProduct`,
  `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.baseChange`,
  `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.trans`,
  `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.dual`,
  `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.dual_tilde_tensor`: permanence properties.
* `TauCeti.Almost.BasicSetup.IsAlmostFiniteProjective.isAlmostIso_dualTensorHom`,
  `TauCeti.Almost.BasicSetup.isAlmostFiniteProjective_of_isAlmostIso_dualTensorHom`: linear
  dual-tensor contraction characterization.
* `TauCeti.Almost.BasicSetup.not_almostFG_finsupp_nat`,
  `TauCeti.Almost.BasicSetup.not_isAlmostFiniteProjective_finsupp_nat`: infinite-rank witness
  $\mathbb{N} \to_0 V$ when $\mathfrak{m} \ne 0$.
-/

public section

open LinearMap Submodule TensorProduct
open scoped Pointwise

namespace TauCeti.Almost.BasicSetup

universe u v w₁

section General

variable {V : Type u} [CommRing V]

/-! ### Gabber–Ramero finite-generation bridge and `IsAlmostFiniteProjective` closure -/

/-- **Gabber–Ramero bridge**: a $V$-module $P$ is almost finite projective over
$S = (V, \mathfrak{m})$
if and only if $P$ is both almost projective and almost finitely generated over $S$. -/
theorem isAlmostFiniteProjective_iff_isAlmostProjective_and_almostFG {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P] :
    S.IsAlmostFiniteProjective P ↔ S.IsAlmostProjective P ∧ S.AlmostFG P := by
  constructor
  · intro h
    refine ⟨isAlmostProjective_iff.mpr fun M N _ _ _ _ p hp f ε hε ↦ ?_, h.almostFG⟩
    obtain ⟨n, u, v, huv⟩ := isAlmostFiniteProjective_iff.mp h ε hε
    obtain ⟨w, hw⟩ := _root_.Module.projective_lifting_property p (f ∘ₗ v) hp
    exact ⟨w ∘ₗ u, by rw [← LinearMap.comp_assoc, hw, LinearMap.comp_assoc, huv,
      LinearMap.comp_smul, LinearMap.comp_id]⟩
  · rintro ⟨hproj, hfg⟩
    rw [isAlmostFiniteProjective_iff_smul_id_mem_range]
    intro ε hε
    refine S.mul_induction_on hε (fun a ha b hb ↦ ?_) fun x y hx hy ↦ by
      rw [add_smul]; exact add_mem hx hy
    obtain ⟨n, φ, hφ⟩ := almostFG_iff.mp hfg (Ideal.span {a})
      (by simpa [Ideal.span_le]) (Submodule.fg_span_singleton a)
    have hmem : ∀ x : P, (a • (LinearMap.id : P →ₗ[V] P)) x ∈ LinearMap.range φ := fun _ ↦
      hφ (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) Submodule.mem_top)
    obtain ⟨u, hu⟩ := hproj.exists_comp_eq_smul φ.rangeRestrict φ.surjective_rangeRestrict
      ((a • LinearMap.id).codRestrict (LinearMap.range φ) hmem) hb
    refine mem_range_dualTensorHom_iff.mpr ⟨n, u, φ, LinearMap.ext fun x ↦ ?_⟩
    simpa [mul_smul, smul_comm a b] using congrArg Subtype.val (LinearMap.congr_fun hu x)

/-- Every almost finite projective $V$-module is almost projective. -/
theorem IsAlmostFiniteProjective.isAlmostProjective {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P] (h : S.IsAlmostFiniteProjective P) :
    S.IsAlmostProjective P :=
  (isAlmostFiniteProjective_iff_isAlmostProjective_and_almostFG.mp h).1

/-- Binary products of almost finite projective $V$-modules are almost finite projective. -/
theorem IsAlmostFiniteProjective.prod {S : BasicSetup V}
    {P₁ : Type v} {P₂ : Type w₁} [AddCommGroup P₁] [_root_.Module V P₁]
    [AddCommGroup P₂] [_root_.Module V P₂]
    (h₁ : S.IsAlmostFiniteProjective P₁) (h₂ : S.IsAlmostFiniteProjective P₂) :
    S.IsAlmostFiniteProjective (P₁ × P₂) := by
  rw [isAlmostFiniteProjective_iff]
  intro ε hε
  obtain ⟨n₁, u₁, v₁, huv₁⟩ := isAlmostFiniteProjective_iff.mp h₁ ε hε
  obtain ⟨n₂, u₂, v₂, huv₂⟩ := isAlmostFiniteProjective_iff.mp h₂ ε hε
  let e : ((Fin n₁ → V) × (Fin n₂ → V)) ≃ₗ[V] (Fin (n₁ + n₂) → V) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) V V).symm ≪≫ₗ
      LinearEquiv.funCongrLeft V V finSumFinEquiv.symm
  refine ⟨n₁ + n₂, e.toLinearMap ∘ₗ u₁.prodMap u₂, v₁.prodMap v₂ ∘ₗ e.symm.toLinearMap, ?_⟩
  ext x <;> simp [← LinearMap.comp_apply, huv₁, huv₂]

/-- Tensor products of almost finite projective $V$-modules are almost finite projective. -/
theorem IsAlmostFiniteProjective.tensorProduct {S : BasicSetup V}
    {P₁ : Type v} {P₂ : Type w₁} [AddCommGroup P₁] [_root_.Module V P₁]
    [AddCommGroup P₂] [_root_.Module V P₂]
    (h₁ : S.IsAlmostFiniteProjective P₁) (h₂ : S.IsAlmostFiniteProjective P₂) :
    S.IsAlmostFiniteProjective (P₁ ⊗[V] P₂) := by
  rw [isAlmostFiniteProjective_iff_smul_id_mem_range]
  intro ε hε
  refine S.mul_induction_on hε (fun a ha b hb ↦ ?_) fun x y hx hy ↦ by
    rw [add_smul]; exact add_mem hx hy
  obtain ⟨n₁, u₁, v₁, huv₁⟩ := isAlmostFiniteProjective_iff.mp h₁ a ha
  obtain ⟨n₂, u₂, v₂, huv₂⟩ := isAlmostFiniteProjective_iff.mp h₂ b hb
  let bF := ((Pi.basisFun V (Fin n₁)).tensorProduct (Pi.basisFun V (Fin n₂))).reindex
    finProdFinEquiv
  refine mem_range_dualTensorHom_iff.mpr
    ⟨n₁ * n₂, bF.equivFun.toLinearMap ∘ₗ TensorProduct.map u₁ u₂,
      TensorProduct.map v₁ v₂ ∘ₗ bF.equivFun.symm.toLinearMap, ?_⟩
  apply TensorProduct.ext'
  intro x₁ x₂
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, ← LinearMap.comp_apply v₁ u₁, ← LinearMap.comp_apply v₂ u₂,
    huv₁, huv₂, LinearMap.smul_apply, LinearMap.id_apply, smul_tmul, tmul_smul, smul_comm b a,
    mul_smul]

/-- Scalar base change $W \otimes_V P$ of an almost finite projective $V$-module $P$ along a
commutative $V$-algebra $W$ is almost finite projective over $(W, \mathfrak{m} W)$. -/
theorem IsAlmostFiniteProjective.baseChange {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P]
    (h : S.IsAlmostFiniteProjective P) (W : Type w₁) [CommRing W] [_root_.Algebra V W] :
    (S.baseChange W).IsAlmostFiniteProjective (W ⊗[V] P) := by
  rw [isAlmostFiniteProjective_iff_smul_id_mem_range]
  intro δ hδ
  rw [baseChange_ideal, Ideal.map] at hδ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hδ
  · rintro _ ⟨ε, hε, rfl⟩
    obtain ⟨n, u, v, huv⟩ := isAlmostFiniteProjective_iff.mp h ε hε
    let b := (Pi.basisFun V (Fin n)).baseChange W
    refine mem_range_dualTensorHom_iff.mpr
      ⟨n, b.equivFun.toLinearMap ∘ₗ u.baseChange W,
        v.baseChange W ∘ₗ b.equivFun.symm.toLinearMap, ?_⟩
    apply LinearMap.restrictScalars_injective V
    apply TensorProduct.ext'
    intro w x
    simp [LinearMap.baseChange_tmul, ← LinearMap.comp_apply, huv,
      _root_.Algebra.algebraMap_eq_smul_one, smul_tmul', tmul_smul]
  · rw [zero_smul]; exact zero_mem _
  · rintro x y _ _ hx hy; rw [add_smul]; exact add_mem hx hy
  · rintro c x _ hx; rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ c hx

/-- Scalar-tower transitivity of almost finite projectivity: if $W$ is almost finite projective
over $S = (V, \mathfrak{m})$ and a $W$-module $N$ is almost finite projective over
$(W, \mathfrak{m} W)$, then $N$ is almost finite projective over $S$. -/
theorem IsAlmostFiniteProjective.trans {S : BasicSetup V}
    {W : Type v} [CommRing W] [_root_.Algebra V W] (hW : S.IsAlmostFiniteProjective W)
    {N : Type w₁} [AddCommGroup N] [_root_.Module V N] [_root_.Module W N] [IsScalarTower V W N]
    (hN : (S.baseChange W).IsAlmostFiniteProjective N) :
    S.IsAlmostFiniteProjective N := by
  rw [isAlmostFiniteProjective_iff_smul_id_mem_range]
  intro ε hε
  refine S.mul_induction_on hε (fun a ha b hb ↦ ?_) fun x y hx hy ↦ by
    rw [add_smul]; exact add_mem hx hy
  have haW : algebraMap V W a ∈ (S.baseChange W).ideal := by
    rw [baseChange_ideal]
    exact Ideal.mem_map_of_mem (algebraMap V W) ha
  obtain ⟨n₁, u₁, v₁, huv₁⟩ := isAlmostFiniteProjective_iff.mp hN (algebraMap V W a) haW
  obtain ⟨n₂, u₂, v₂, huv₂⟩ := isAlmostFiniteProjective_iff.mp hW b hb
  let u₂' : (Fin n₁ → W) →ₗ[V] (Fin n₁ → Fin n₂ → V) := LinearMap.compLeft u₂ (Fin n₁)
  let v₂' : (Fin n₁ → Fin n₂ → V) →ₗ[V] (Fin n₁ → W) := LinearMap.compLeft v₂ (Fin n₁)
  let e : (Fin n₁ → Fin n₂ → V) ≃ₗ[V] (Fin (n₁ * n₂) → V) :=
    (LinearEquiv.curry V V (Fin n₁) (Fin n₂)).symm ≪≫ₗ
      LinearEquiv.funCongrLeft V V finProdFinEquiv.symm
  refine mem_range_dualTensorHom_iff.mpr
    ⟨n₁ * n₂, e.toLinearMap ∘ₗ u₂' ∘ₗ u₁.restrictScalars V,
      v₁.restrictScalars V ∘ₗ v₂' ∘ₗ e.symm.toLinearMap, ?_⟩
  ext x
  have h1 : v₂' (u₂' (u₁ x)) = b • u₁ x := by
    ext i
    exact LinearMap.congr_fun huv₂ (u₁ x i)
  have h2 := LinearMap.congr_fun huv₁ x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h2 ⊢
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.coe_restrictScalars,
    h1, LinearMap.map_smul_of_tower, h2, algebraMap_smul, smul_comm b a, mul_smul]

/-- The $V$-linear dual $\mathrm{Hom}_V(P, V)$ of an almost finite projective $V$-module $P$ is
almost finite projective over $S$. -/
theorem IsAlmostFiniteProjective.dual {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P] (h : S.IsAlmostFiniteProjective P) :
    S.IsAlmostFiniteProjective (_root_.Module.Dual V P) := by
  rw [isAlmostFiniteProjective_iff]
  intro ε hε
  obtain ⟨n, u, v, huv⟩ := isAlmostFiniteProjective_iff.mp h ε hε
  let e : _root_.Module.Dual V (Fin n → V) ≃ₗ[V] (Fin n → V) :=
    (Pi.basisFun V (Fin n)).dualBasis.equivFun
  refine ⟨n, e.toLinearMap ∘ₗ v.dualMap, u.dualMap ∘ₗ e.symm.toLinearMap, ?_⟩
  ext φ x
  simpa using congrArg φ (LinearMap.congr_fun huv x)

/-- If $P$ is almost finite projective over $S$ (in the same universe as $V$), then
$\mathrm{Hom}_V(\widetilde{\mathfrak{m}} \otimes_V P, V)$ is almost finite projective over $S$. -/
theorem IsAlmostFiniteProjective.dual_tilde_tensor {S : BasicSetup V}
    {P : Type u} [AddCommGroup P] [_root_.Module V P] (h : S.IsAlmostFiniteProjective P) :
    S.IsAlmostFiniteProjective (_root_.Module.Dual V (S.tilde ⊗[V] P)) :=
  ((S.isAlmostIso_tildeAct (ModuleCat.of V P)).isAlmostFiniteProjective_iff.mpr h).dual

/-! ### Linear contraction for almost finite projective modules -/

private theorem isAlmostIso_of_ker_and_range {S : BasicSetup V} {M : Type v} {N : Type w₁}
    [AddCommGroup M] [_root_.Module V M] [AddCommGroup N] [_root_.Module V N] (f : M →ₗ[V] N)
    (hker : ∀ ε ∈ S.ideal, ∀ z : M, f z = 0 → ε • z = 0)
    (hrange : ∀ ε ∈ S.ideal, ∀ y : N, ∃ x : M, f x = ε • y) :
    S.IsAlmostIso f := by
  refine isAlmostIso_iff.mpr ⟨isAlmostZero_iff.mpr fun ε hε z ↦ Subtype.ext (hker ε hε z.1 z.2),
    isAlmostZero_iff.mpr fun ε hε y ↦ ?_⟩
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact hrange ε hε h

/-- If $P$ is almost finite projective over $S$, then for every $V$-module $N$ the linear
contraction map $\mathrm{Hom}_V(P, V) \otimes_V N \to \mathrm{Hom}_V(P, N)$ is an almost
isomorphism over $S$. -/
theorem IsAlmostFiniteProjective.isAlmostIso_dualTensorHom {S : BasicSetup V}
    {P : Type v} {N : Type w₁} [AddCommGroup P] [_root_.Module V P]
    [AddCommGroup N] [_root_.Module V N] (hP : S.IsAlmostFiniteProjective P) :
    S.IsAlmostIso (M := _root_.Module.Dual V P ⊗[V] N) (N := P →ₗ[V] N)
      (dualTensorHom V P N) := by
  refine isAlmostIso_of_ker_and_range (M := _root_.Module.Dual V P ⊗[V] N) (N := P →ₗ[V] N)
    (dualTensorHom V P N) (fun ε hε z hz ↦ ?_) (fun ε hε h ↦ ?_)
  all_goals
    obtain ⟨n, u, v, huv⟩ := isAlmostFiniteProjective_iff.mp hP ε hε
    let v_star : (P →ₗ[V] N) →ₗ[V] ((Fin n → V) →ₗ[V] N) := LinearMap.lcomp V N v
  · have hnat_v : dualTensorHom V (Fin n → V) N ∘ₗ v.dualMap.rTensor N =
        v_star ∘ₗ dualTensorHom V P N := by
      apply TensorProduct.ext'; intro φ x; ext y; simp [v_star]
    have hz_free : dualTensorHom V (Fin n → V) N (v.dualMap.rTensor N z) = 0 := by
      rw [← LinearMap.comp_apply, hnat_v, LinearMap.comp_apply, hz, map_zero]
    have hvz : v.dualMap.rTensor N z = 0 :=
      (dualTensorHom_bijective (R := V) (M := Fin n → V) (N := N)).1
        (hz_free.trans (map_zero _).symm)
    have huv_dual : u.dualMap ∘ₗ v.dualMap = ε • LinearMap.id := by
      ext φ x; simpa using congrArg φ (LinearMap.congr_fun huv x)
    calc ε • z
        = (ε • LinearMap.id : _root_.Module.Dual V P →ₗ[V] _root_.Module.Dual V P).rTensor N z := by
            simp [LinearMap.rTensor_smul]
      _ = u.dualMap.rTensor N (v.dualMap.rTensor N z) := by
            rw [← huv_dual, LinearMap.rTensor_comp, LinearMap.comp_apply]
      _ = 0 := by rw [hvz, map_zero]
  · let u_star : ((Fin n → V) →ₗ[V] N) →ₗ[V] (P →ₗ[V] N) := LinearMap.lcomp V N u
    have hnat_u : dualTensorHom V P N ∘ₗ u.dualMap.rTensor N =
        u_star ∘ₗ dualTensorHom V (Fin n → V) N := by
      apply TensorProduct.ext'; intro φ x; ext y; simp [u_star]
    obtain ⟨w₀, hw₀⟩ := (dualTensorHom_bijective (R := V) (M := Fin n → V) (N := N)).2 (v_star h)
    refine ⟨u.dualMap.rTensor N w₀, ?_⟩
    rw [← LinearMap.comp_apply, hnat_u, LinearMap.comp_apply, hw₀]
    ext x
    simpa [u_star, v_star] using congrArg h (LinearMap.congr_fun huv x)

/-- Conversely, if the self-contraction $\mathrm{Hom}_V(P, V) \otimes_V P \to \mathrm{Hom}_V(P, P)$
is an almost isomorphism over $S$, then $P$ is almost finite projective over $S$. -/
theorem isAlmostFiniteProjective_of_isAlmostIso_dualTensorHom {S : BasicSetup V}
    {P : Type v} [AddCommGroup P] [_root_.Module V P]
    (h : S.IsAlmostIso (M := _root_.Module.Dual V P ⊗[V] P) (N := P →ₗ[V] P)
      (dualTensorHom V P P)) :
    S.IsAlmostFiniteProjective P := by
  obtain ⟨_, hcoker⟩ := (isAlmostIso_iff (M := _root_.Module.Dual V P ⊗[V] P)
    (N := P →ₗ[V] P)).mp h
  rw [isAlmostFiniteProjective_iff_smul_id_mem_range]
  exact fun _ hε ↦ (_root_.Module.isTorsionBySet_quotient_iff _ _).mp
    (isAlmostZero_iff_isTorsionBySet.mp hcoker) LinearMap.id _ hε

/-! ### Infinite-rank non-finitely-generated witness at the module level -/

/-- Whenever $\mathfrak{m} \ne 0$, the countable free $V$-module $\mathbb{N} \to_0 V$ is not
almost finitely generated over $S = (V, \mathfrak{m})$. -/
theorem not_almostFG_finsupp_nat {S : BasicSetup V} (hS : S.ideal ≠ ⊥) :
    ¬ S.AlmostFG (ℕ →₀ V) := by
  intro hfg
  obtain ⟨ε, hε, hε0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨n, φ, hφ⟩ := almostFG_iff.mp hfg (Ideal.span {ε})
    (by simpa [Ideal.span_le]) (Submodule.fg_span_singleton ε)
  let supp : Finset ℕ := Finset.univ.biUnion fun i : Fin n ↦ (φ (Pi.single i 1)).support
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset supp
  have hmem : (ε • Finsupp.single k (1 : V)) ∈ LinearMap.range φ :=
    hφ (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ε) Submodule.mem_top)
  obtain ⟨c, hc⟩ := hmem
  let evalk : (ℕ →₀ V) →ₗ[V] V := Finsupp.lapply k
  have hck : evalk (φ c) = 0 := by
    rw [← (Pi.basisFun V (Fin n)).sum_repr c, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Pi.basisFun_apply, map_smul, map_smul, smul_eq_mul]
    have hzero : evalk (φ (Pi.single i 1)) = 0 :=
      Finsupp.notMem_support_iff.mp fun hks ↦
        hk (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hks⟩)
    rw [hzero, mul_zero]
  have hεk := congrArg evalk hc
  simp only [evalk, Finsupp.lapply_apply, Finsupp.smul_single_one,
    Finsupp.single_eq_same] at hck hεk
  exact hε0 (hεk.symm.trans hck)

/-- Whenever $\mathfrak{m} \ne 0$, the countable free $V$-module $\mathbb{N} \to_0 V$ is not
almost finite projective over $S = (V, \mathfrak{m})$. -/
theorem not_isAlmostFiniteProjective_finsupp_nat {S : BasicSetup V} (hS : S.ideal ≠ ⊥) :
    ¬ S.IsAlmostFiniteProjective (ℕ →₀ V) :=
  fun h ↦ not_almostFG_finsupp_nat hS h.almostFG

end General

end TauCeti.Almost.BasicSetup
