module

public import PaperLib.RingTheory.Almost.Flat
public import TauCeti.RingTheory.Almost.RootSetup

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.RingTheory.Almost.Finiteness.Presentation
import TauCeti.RingTheory.Flat.FractionRing
import TauCeti.RingTheory.Ideal.IdempotentFG

/-!
# Almost Faithfully Flat Descent and Separation Witnesses

Building on `PaperLib.RingTheory.Almost.Flat`, this module establishes almost faithfully flat
descent along a commutative `V`-algebra `W` over a basic setup `S = (V, m)` together with
nontrivial separation witnesses:

1. **Algebra reflection**: for an almost faithfully flat `V`-algebra `W`, reflection of
   `IsAlmostZero` on `W ⊗[V] N`, reflection of complex homology (`g ∘ₗ f = 0`), kernels, and
   cokernels of `baseChange W`, and reflection of `IsAlmostIso` along `u.baseChange W`.
2. **Descent of almost flatness and faithfulness**: `W ⊗[V] N` is almost flat, almost faithful, or
   almost faithfully flat over `S.baseChange W` if and only if `N` has the corresponding property
   over `S`.
3. **Base change and descent of almost finiteness**: scalar base change of `AlmostFG` and
   `AlmostFP` along arbitrary commutative `V`-algebras `W`, and faithfully flat descent of
   `AlmostFG` and `AlmostFP` when `W` is almost faithfully flat over `S`.
4. **Nontrivial separation witnesses**: over `classical ℤ = (ℤ, ℤ)`, `ℚ` is almost flat without
   being almost faithful while `ℤ × ZMod 2` is almost faithful without being almost flat; over any
   compatible root setup `ofCompatibleRoots hp hϖ` with `ϖ 0` a non-unit non-zerodivisor (realized
   unconditionally over `AddMonoidAlgebra ℤ ℚ≥0`), `V ⧸ m` is nontrivial and almost flat without
   being flat over `V`, whereas `V ⧸ Ideal.span {ϖ 0}` is not almost flat.

## Main declarations

* `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostZero_homology_lTensor_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostZero_ker_lTensor_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostIso_lTensor_iff`
* `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostZero_baseChange_tensorProduct_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostZero_homology_baseChange_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostZero_ker_baseChange_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostZero_quotient_range_baseChange_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostIso_baseChange_iff`
* `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostFlat_baseChange_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostFaithful_baseChange_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.isAlmostFaithfullyFlat_baseChange_iff`
* `TauCeti.Almost.BasicSetup.AlmostFG.baseChange`,
  `TauCeti.Almost.BasicSetup.AlmostFP.baseChange`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.almostFG_baseChange_iff`,
  `TauCeti.Almost.BasicSetup.IsAlmostFaithfullyFlat.almostFP_baseChange_iff`
* `TauCeti.Almost.BasicSetup.isAlmostFlat_classical_int_rat_and_not_isAlmostFaithful`,
  `TauCeti.Almost.BasicSetup.isAlmostFaithful_classical_int_prod_zmod_two_and_not_isAlmostFlat`,
  `TauCeti.Almost.BasicSetup.not_isAlmostFaithfullyFlat_classical_int_rat`,
  `TauCeti.Almost.BasicSetup.not_isAlmostFaithfullyFlat_classical_int_prod_zmod_two`,
  `TauCeti.Almost.BasicSetup.not_isAlmostFaithfullyFlat_classical_int_zmod_two`,
  `TauCeti.Almost.BasicSetup.isSMulRegular_root_of_zero`,
  `TauCeti.Almost.BasicSetup.ofCompatibleRoots_separation_witnesses`,
  `TauCeti.Almost.BasicSetup.exists_compatible_roots_separation_witness`
-/

public section

open TensorProduct
open scoped Pointwise NNRat

namespace TauCeti.Almost.BasicSetup

universe u v w w₁ w₂ w₃

/-! ### Module-level and algebra-level reflection and descent -/

section Reflection

variable {V : Type u} [CommRing V] {S : BasicSetup V}

/-- **Homology reflection (`lTensor` form)**: over an almost faithfully flat `V`-module `M`, the
homology of `M ⊗[V] N_•` (`g ∘ₗ f = 0`) is almost zero iff `ker g ⧸ im f` is almost zero. -/
theorem IsAlmostFaithfullyFlat.isAlmostZero_homology_lTensor_iff
    {M : Type w} [AddCommGroup M] [_root_.Module V M] (hM : S.IsAlmostFaithfullyFlat M)
    {N₁ : Type w₁} {N₂ : Type w₂} {N₃ : Type w₃}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    [AddCommGroup N₃] [_root_.Module V N₃]
    {f : N₁ →ₗ[V] N₂} {g : N₂ →ₗ[V] N₃} (hgf : g ∘ₗ f = 0) :
    S.IsAlmostZero (LinearMap.ker (g.lTensor M) ⧸
        (LinearMap.range (f.lTensor M)).comap (LinearMap.ker (g.lTensor M)).subtype) ↔
      S.IsAlmostZero (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) := by
  rw [hM.isAlmostFlat.isAlmostZero_homology_lTensor_iff_tensorProduct hgf]
  exact ⟨hM.of_tensorProduct_isAlmostZero, fun h ↦ h.tensorProduct M⟩

/-- **Kernel reflection (`lTensor` form)** for an almost faithfully flat `V`-module. -/
theorem IsAlmostFaithfullyFlat.isAlmostZero_ker_lTensor_iff
    {M : Type w} [AddCommGroup M] [_root_.Module V M] (hM : S.IsAlmostFaithfullyFlat M)
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommGroup N₁] [_root_.Module V N₁]
    [AddCommGroup N₂] [_root_.Module V N₂] (u : N₁ →ₗ[V] N₂) :
    S.IsAlmostZero (LinearMap.ker (u.lTensor M)) ↔ S.IsAlmostZero (LinearMap.ker u) := by
  let f₀ : PUnit.{1} →ₗ[V] N₁ := 0
  have hb₁ : (LinearMap.range (f₀.lTensor M)).comap (LinearMap.ker (u.lTensor M)).subtype = ⊥ := by
    simp [f₀, Submodule.ker_subtype]
  have hb₂ : (LinearMap.range f₀).comap (LinearMap.ker u).subtype = ⊥ := by
    simp [f₀, Submodule.ker_subtype]
  exact ((Submodule.quotEquivOfEqBot _ hb₁).isAlmostZero_iff S).symm.trans <|
    (hM.isAlmostZero_homology_lTensor_iff (f := f₀) (g := u) (by simp [f₀])).trans
      ((Submodule.quotEquivOfEqBot _ hb₂).isAlmostZero_iff S)

/-- **Almost isomorphism reflection (`lTensor` form)** for an almost faithfully flat `V`-module. -/
theorem IsAlmostFaithfullyFlat.isAlmostIso_lTensor_iff
    {M : Type w} [AddCommGroup M] [_root_.Module V M] (hM : S.IsAlmostFaithfullyFlat M)
    {N₁ : Type w₁} {N₂ : Type w₂} [AddCommGroup N₁] [_root_.Module V N₁]
    [AddCommGroup N₂] [_root_.Module V N₂] (u : N₁ →ₗ[V] N₂) :
    S.IsAlmostIso (u.lTensor M) ↔ S.IsAlmostIso u := by
  rw [isAlmostIso_iff, isAlmostIso_iff, hM.isAlmostZero_ker_lTensor_iff,
    hM.isAlmostFaithful.isAlmostZero_quotient_range_lTensor_iff]

end Reflection

private noncomputable def homologyQuotEquivMapMkQ {V : Type u} [CommRing V]
    {A B C : Type*} [AddCommGroup A] [_root_.Module V A] [AddCommGroup B] [_root_.Module V B]
    [AddCommGroup C] [_root_.Module V C] (u : A →ₗ[V] B) (v : B →ₗ[V] C) :
    (LinearMap.ker v ⧸ (LinearMap.range u).comap (LinearMap.ker v).subtype) ≃ₗ[V]
      (LinearMap.ker v).map (LinearMap.range u).mkQ := by
  let q := (LinearMap.range u).mkQ.comp (LinearMap.ker v).subtype
  exact Submodule.quotEquivOfEq _ _ (by ext x; simp [q]) ≪≫ₗ q.quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype])

section AlgebraDescent

variable {V : Type u} [CommRing V] {S : BasicSetup V} {W : Type w} [CommRing W] [Algebra V W]

/-- **Almost zero reflection**: for an almost faithfully flat `V`-algebra `W`, `W ⊗[V] N` is
almost zero over `S.baseChange W` if and only if `N` is almost zero over `S`. -/
theorem IsAlmostFaithfullyFlat.isAlmostZero_baseChange_tensorProduct_iff
    (hW : S.IsAlmostFaithfullyFlat W) (N : Type v) [AddCommGroup N] [_root_.Module V N] :
    (S.baseChange W).IsAlmostZero (W ⊗[V] N) ↔ S.IsAlmostZero N := by
  rw [isAlmostZero_baseChange_iff (S := S) (W := W)]
  exact ⟨hW.of_tensorProduct_isAlmostZero, fun hN ↦ hN.tensorProduct W⟩

/-- **Homology reflection (`baseChange` form)**: for an almost faithfully flat `V`-algebra `W` and
`g ∘ₗ f = 0`, `(ker (g.baseChange W)).map (range (f.baseChange W)).mkQ` is almost zero over
`S.baseChange W` iff `ker g ⧸ (range f).comap (ker g).subtype` is almost zero over `S`. -/
theorem IsAlmostFaithfullyFlat.isAlmostZero_homology_baseChange_iff
    (hW : S.IsAlmostFaithfullyFlat W) {N₁ : Type w₁} {N₂ : Type w₂} {N₃ : Type w₃}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    [AddCommGroup N₃] [_root_.Module V N₃]
    {f : N₁ →ₗ[V] N₂} {g : N₂ →ₗ[V] N₃} (hgf : g ∘ₗ f = 0) :
    (S.baseChange W).IsAlmostZero
        ((LinearMap.ker (g.baseChange W)).map (LinearMap.range (f.baseChange W)).mkQ) ↔
      S.IsAlmostZero (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) := by
  rw [isAlmostZero_baseChange_iff (S := S) (W := W), ← hW.isAlmostZero_homology_lTensor_iff hgf,
    (homologyQuotEquivMapMkQ (f.lTensor W) (g.lTensor W)).isAlmostZero_iff S,
    isAlmostZero_iff, isAlmostZero_iff]
  have hmk (r : V) (z : W ⊗[V] N₂) :
      r • (Submodule.Quotient.mk z : (W ⊗[V] N₂) ⧸ LinearMap.range (f.baseChange W)) = 0 ↔
        r • (Submodule.Quotient.mk z : (W ⊗[V] N₂) ⧸ LinearMap.range (f.lTensor W)) = 0 := by
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero, ← Submodule.restrictScalars_mem V,
      show (LinearMap.range (f.baseChange W)).restrictScalars V = LinearMap.range (f.lTensor W)
        by ext; simp [← LinearMap.restrictScalars_baseChange]]
  refine ⟨fun h ε hε ⟨_, z, hz, rfl⟩ ↦ Subtype.ext ((hmk ε z).mp (congrArg Subtype.val
      (h ε hε ⟨_, z, by
        change (g.baseChange W).restrictScalars V z = 0
        rwa [LinearMap.restrictScalars_baseChange], rfl⟩))),
    fun h ε hε ⟨_, z, hz, rfl⟩ ↦ Subtype.ext ((hmk ε z).mpr (congrArg Subtype.val
      (h ε hε ⟨_, z, by
        change (g.baseChange W).restrictScalars V z = 0 at hz
        rwa [LinearMap.restrictScalars_baseChange] at hz, rfl⟩)))⟩

/-- **Kernel reflection (`baseChange` form)** for almost faithfully flat `V`-algebras. -/
theorem IsAlmostFaithfullyFlat.isAlmostZero_ker_baseChange_iff
    (hW : S.IsAlmostFaithfullyFlat W) {N₁ : Type w₁} {N₂ : Type w₂}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    (u : N₁ →ₗ[V] N₂) :
    (S.baseChange W).IsAlmostZero (LinearMap.ker (u.baseChange W)) ↔
      S.IsAlmostZero (LinearMap.ker u) := by
  rw [BasicSetup.isAlmostZero_ker_baseChange_iff (f := u.baseChange W),
    LinearMap.restrictScalars_baseChange, hW.isAlmostZero_ker_lTensor_iff]

/-- **Cokernel reflection (`baseChange` form)** for almost faithfully flat `V`-algebras. -/
theorem IsAlmostFaithfullyFlat.isAlmostZero_quotient_range_baseChange_iff
    (hW : S.IsAlmostFaithfullyFlat W) {N₁ : Type w₁} {N₂ : Type w₂}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    (u : N₁ →ₗ[V] N₂) :
    (S.baseChange W).IsAlmostZero ((W ⊗[V] N₂) ⧸ LinearMap.range (u.baseChange W)) ↔
      S.IsAlmostZero (N₂ ⧸ LinearMap.range u) := by
  rw [BasicSetup.isAlmostZero_quotient_range_baseChange_iff (f := u.baseChange W),
    LinearMap.restrictScalars_baseChange,
    hW.isAlmostFaithful.isAlmostZero_quotient_range_lTensor_iff]

/-- **Almost isomorphism reflection (`baseChange` form)** for almost faithfully flat algebras. -/
theorem IsAlmostFaithfullyFlat.isAlmostIso_baseChange_iff
    (hW : S.IsAlmostFaithfullyFlat W) {N₁ : Type w₁} {N₂ : Type w₂}
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    (u : N₁ →ₗ[V] N₂) :
    (S.baseChange W).IsAlmostIso (u.baseChange W) ↔ S.IsAlmostIso u := by
  rw [BasicSetup.isAlmostIso_baseChange_iff (f := u.baseChange W),
    LinearMap.restrictScalars_baseChange, hW.isAlmostIso_lTensor_iff]

/-- **Descent of almost flatness** along an almost faithfully flat `V`-algebra `W`. -/
theorem IsAlmostFaithfullyFlat.isAlmostFlat_baseChange_iff
    (hW : S.IsAlmostFaithfullyFlat W) (N : Type v) [AddCommGroup N] [_root_.Module V N] :
    (S.baseChange W).IsAlmostFlat (W ⊗[V] N) ↔ S.IsAlmostFlat N := by
  refine ⟨fun hWN ↦ (isAlmostFlat_iff_forall_ideal S N).mpr fun I ↦ ?_, fun hN ↦ hN.baseChange W⟩
  rw [← hW.isAlmostZero_ker_lTensor_iff]
  let eK := LinearMap.kerEquivOfComp (TensorProduct.leftComm V I W N)
    (TensorProduct.leftComm V V W N) (f := I.subtype.rTensor (W ⊗[V] N))
    (g := (I.subtype.rTensor N).lTensor W) (by ext a w n; rfl)
  exact (eK.isAlmostZero_iff S).mp ((hW.isAlmostFlat.trans hWN).ker_rTensor I.injective_subtype)

/-- **Descent of almost faithfulness** along an almost faithfully flat `V`-algebra `W`. -/
theorem IsAlmostFaithfullyFlat.isAlmostFaithful_baseChange_iff
    (hW : S.IsAlmostFaithfullyFlat W) (N : Type v) [AddCommGroup N] [_root_.Module V N] :
    (S.baseChange W).IsAlmostFaithful (W ⊗[V] N) ↔ S.IsAlmostFaithful N := by
  refine ⟨fun hWN ↦ (isAlmostFaithful_iff (S := S)).mpr fun P _ _ hNP ↦ ?_,
    fun hN ↦ hN.baseChange W⟩
  let e := (AlgebraTensorModule.distribBaseChange V W N P).symm
  exact (hW.isAlmostZero_baseChange_tensorProduct_iff P).mp <| hWN.of_tensorProduct_isAlmostZero <|
    (e.isAlmostZero_iff (S.baseChange W)).mpr
      ((isAlmostZero_baseChange_iff S W _).mpr (hNP.tensorProduct W))

/-- **Descent of almost faithful flatness** along an almost faithfully flat `V`-algebra `W`. -/
theorem IsAlmostFaithfullyFlat.isAlmostFaithfullyFlat_baseChange_iff
    (hW : S.IsAlmostFaithfullyFlat W) (N : Type v) [AddCommGroup N] [_root_.Module V N] :
    (S.baseChange W).IsAlmostFaithfullyFlat (W ⊗[V] N) ↔ S.IsAlmostFaithfullyFlat N := by
  rw [isAlmostFaithfullyFlat_iff, isAlmostFaithfullyFlat_iff,
    hW.isAlmostFlat_baseChange_iff, hW.isAlmostFaithful_baseChange_iff]

private theorem exists_fg_le_ideal_map_le {I : Ideal V} {J : Ideal W}
    (hJ : J ≤ I.map (algebraMap V W)) (hJfg : J.FG) :
    ∃ m₀ : Ideal V, m₀ ≤ I ∧ m₀.FG ∧ J ≤ m₀.map (algebraMap V W) := by
  classical
  obtain ⟨s, rfl⟩ := hJfg
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, bot_le, Submodule.fg_bot, by simp⟩
  | insert x s _ ih =>
    rw [Finset.coe_insert, Ideal.span_insert] at hJ ⊢
    obtain ⟨m₁, hm₁I, hm₁fg, hm₁⟩ := ih (le_sup_right.trans hJ)
    have hx : x ∈ Ideal.span (algebraMap V W '' (I : Set V)) :=
      hJ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self x))
    rw [Submodule.mem_span_image_iff_exists_fun] at hx
    obtain ⟨t, htI, c, rfl⟩ := hx
    refine ⟨m₁ ⊔ Ideal.span (t : Set V), sup_le hm₁I (Ideal.span_le.mpr htI),
      Submodule.FG.sup hm₁fg ⟨t, rfl⟩, sup_le ?_ (hm₁.trans (Ideal.map_mono le_sup_left))⟩
    rw [Ideal.span_singleton_le_iff_mem]
    exact sum_mem fun a _ ↦ Submodule.smul_mem _ (c a)
      (Ideal.mem_map_of_mem _ (Submodule.mem_sup_right (Ideal.subset_span a.2)))

private theorem algebraMap_smul_tmul {M : Type*} [AddCommGroup M] [_root_.Module V M]
    (a : V) (w : W) (y : M) : algebraMap V W a • (w ⊗ₜ[V] y) = w ⊗ₜ[V] (a • y) := by
  rw [smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul]

private theorem ideal_map_smul_top_le_range_baseChange {M N : Type*}
    [AddCommGroup M] [_root_.Module V M] [AddCommGroup N] [_root_.Module V N]
    {K : Ideal V} {φ : M →ₗ[V] N} (hφ : K • (⊤ : Submodule V N) ≤ LinearMap.range φ) :
    K.map (algebraMap V W) • (⊤ : Submodule W (W ⊗[V] N)) ≤ LinearMap.range (φ.baseChange W) := by
  have hgen : ∀ a ∈ K, ∀ z : W ⊗[V] N,
      algebraMap V W a • z ∈ LinearMap.range (φ.baseChange W) := fun a ha z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul b y =>
      obtain ⟨v, hv⟩ := hφ (Submodule.smul_mem_smul ha Submodule.mem_top : a • y ∈ _)
      exact ⟨b ⊗ₜ v, by rw [LinearMap.baseChange_tmul, hv, ← algebraMap_smul_tmul]⟩
    | add u v hu hv => rw [smul_add]; exact add_mem hu hv
  exact Submodule.smul_le.mpr fun r hr z _ ↦ Submodule.span_induction
    (p := fun r _ ↦ r • z ∈ LinearMap.range (φ.baseChange W))
    (fun r hmem ↦ by obtain ⟨a, ha, rfl⟩ := hmem; exact hgen a ha z) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_smul]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [smul_assoc]; exact Submodule.smul_mem _ c hx) hr

private theorem map_smul_ker_subtype_baseChange_eq_zero {N : Type v}
    [AddCommGroup N] [_root_.Module V N] {K : Ideal V} {P : Submodule V N}
    (hKP : K • (⊤ : Submodule V N) ≤ P) {x : W ⊗[V] P} (hx : P.subtype.baseChange W x = 0)
    {r : W} (hr : r ∈ K.map (algebraMap V W)) : r • x = 0 := by
  refine Submodule.span_induction (p := fun r _ ↦ r • x = 0) (fun r hmem ↦ ?_)
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [add_smul, ha, hb, add_zero])
    (fun w _ _ ha ↦ by rw [smul_assoc, ha, smul_zero]) hr
  obtain ⟨k, hk, rfl⟩ := hmem
  let μ : N →ₗ[V] P :=
    { toFun n := ⟨k • n, hKP (Submodule.smul_mem_smul hk Submodule.mem_top)⟩
      map_add' n₁ n₂ := Subtype.ext (smul_add k n₁ n₂)
      map_smul' c n := Subtype.ext (smul_comm k c n) }
  have hμ : μ ∘ₗ P.subtype = k • LinearMap.id := LinearMap.ext fun _ ↦ Subtype.ext rfl
  have hbase : ∀ z : W ⊗[V] P,
      (k • LinearMap.id : P →ₗ[V] P).baseChange W z = algebraMap V W k • z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul w p =>
      rw [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply,
        ← algebraMap_smul_tmul]
    | add u v hu hv => rw [map_add, smul_add, hu, hv]
  rw [← hbase x, ← hμ, LinearMap.baseChange_comp, LinearMap.comp_apply, hx, map_zero]

private theorem exists_ker_subtype_baseChange_eq_smul {M N : Type*}
    [AddCommGroup M] [_root_.Module V M] [AddCommGroup N] [_root_.Module V N]
    {K : Ideal V} {φ : M →ₗ[V] N} (hφ : K • (⊤ : Submodule V N) ≤ LinearMap.range φ)
    {y : W ⊗[V] M} (hy : y ∈ LinearMap.ker (φ.baseChange W))
    {b : W} (hb : b ∈ K.map (algebraMap V W)) :
    ∃ z₀ : W ⊗[V] LinearMap.ker φ, (LinearMap.ker φ).subtype.baseChange W z₀ = b • y := by
  have hkerA : (LinearMap.range φ).subtype.baseChange W (φ.rangeRestrict.baseChange W y) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]; exact hy
  have hby : φ.rangeRestrict.baseChange W (b • y) = 0 := by
    rw [map_smul]; exact map_smul_ker_subtype_baseChange_eq_zero hφ hkerA hb
  have hkeq : LinearMap.ker φ.rangeRestrict = LinearMap.ker φ := by ext; simp [LinearMap.mem_ker]
  obtain ⟨z, hz⟩ := (lTensor_exact W (LinearMap.exact_subtype_ker_map φ.rangeRestrict)
    (LinearMap.surjective_rangeRestrict φ) (b • y)).mp hby
  refine ⟨(LinearEquiv.ofEq _ _ hkeq).lTensor W z, Eq.trans ?_ hz⟩
  exact LinearMap.congr_fun (by ext w u; rfl :
    ((LinearMap.ker φ).subtype.baseChange W).restrictScalars V ∘ₗ
      ((LinearEquiv.ofEq _ _ hkeq).lTensor W).toLinearMap =
    (LinearMap.ker φ.rangeRestrict).subtype.lTensor W) z

end AlgebraDescent

/-! ### Base change and descent of `AlmostFG` and `AlmostFP` -/

section FinitenessBaseChangeAndDescent

variable {V : Type u} [CommRing V] {S : BasicSetup V}

/-- **Base change of `AlmostFG`** along any commutative `V`-algebra `W`. -/
theorem AlmostFG.baseChange {N : Type v} [AddCommGroup N] [_root_.Module V N]
    (hN : S.AlmostFG N) (W : Type w) [CommRing W] [Algebra V W] :
    (S.baseChange W).AlmostFG (W ⊗[V] N) := by
  rw [almostFG_iff]
  intro J hJ hJfg
  obtain ⟨m₀, hm₀, hm₀fg, hJm₀⟩ := exists_fg_le_ideal_map_le (S.baseChange_ideal W ▸ hJ) hJfg
  obtain ⟨n, φ, hφ⟩ := almostFG_iff.mp hN m₀ hm₀ hm₀fg
  refine ⟨n, φ.baseChange W ∘ₗ (TensorProduct.piScalarRight V W W (Fin n)).symm.toLinearMap,
    (Submodule.smul_mono_left hJm₀).trans ?_⟩
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  exact ideal_map_smul_top_le_range_baseChange hφ

/-- **Base change of `AlmostFP`** along any commutative `V`-algebra `W`. -/
theorem AlmostFP.baseChange {N : Type v} [AddCommGroup N] [_root_.Module V N]
    (hN : S.AlmostFP N) (W : Type w) [CommRing W] [Algebra V W] :
    (S.baseChange W).AlmostFP (W ⊗[V] N) := by
  rw [almostFP_iff]
  intro J hJ hJfg
  obtain ⟨m₀, hm₀, hm₀fg, hJm₀⟩ := exists_fg_le_ideal_map_le (S.baseChange_ideal W ▸ hJ) hJfg
  obtain ⟨K, hKfg, hK, hm₀K⟩ :=
    Ideal.exists_fg_le_pow_of_isIdempotentElem S.isIdempotentElem hm₀fg hm₀ 2
  obtain ⟨r, n, ψ, φ, hφψ, hφ, hψ⟩ := almostFP_iff.mp hN K hK hKfg
  let e_r := (TensorProduct.piScalarRight V W W (Fin r)).symm
  let e_n := (TensorProduct.piScalarRight V W W (Fin n)).symm
  let ψW : (Fin r → W) →ₗ[W] (Fin n → W) :=
    e_n.symm.toLinearMap ∘ₗ ψ.baseChange W ∘ₗ e_r.toLinearMap
  let φW : (Fin n → W) →ₗ[W] W ⊗[V] N := φ.baseChange W ∘ₗ e_n.toLinearMap
  have hJK2 : J ≤ K.map (algebraMap V W) ^ 2 :=
    hJm₀.trans ((Ideal.map_mono hm₀K).trans (by rw [Ideal.map_pow]))
  refine ⟨r, n, ψW, φW, LinearMap.ext fun x ↦ ?_,
    (Submodule.smul_mono_left (hJK2.trans (Ideal.pow_le_self (by norm_num)))).trans ?_,
    (Submodule.smul_mono_left hJK2).trans ?_⟩
  · simp only [φW, ψW, LinearMap.comp_apply, LinearEquiv.coe_coe, e_n.apply_symm_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hφψ]; simp
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
    exact ideal_map_smul_top_le_range_baseChange hφ
  · rw [sq, Submodule.mul_smul]
    refine Submodule.smul_le.mpr fun a ha _ hx ↦ Submodule.smul_induction_on hx
      (fun b hb x hxker ↦ ?_) fun _ _ hu hv ↦ by rw [smul_add]; exact add_mem hu hv
    obtain ⟨z₀, hz'⟩ := exists_ker_subtype_baseChange_eq_smul hφ hxker hb
    have hgen : ∀ k ∈ K, ∀ s : W ⊗[V] LinearMap.ker φ,
        algebraMap V W k • (LinearMap.ker φ).subtype.baseChange W s ∈
          LinearMap.range (ψ.baseChange W) := fun k hk s ↦ by
      induction s using TensorProduct.inductionOn with
      | tmul w u =>
        obtain ⟨t, ht⟩ := hψ (Submodule.smul_mem_smul hk u.2)
        exact ⟨w ⊗ₜ t, by
          rw [LinearMap.baseChange_tmul, ht, LinearMap.baseChange_tmul]
          exact (algebraMap_smul_tmul k w u.1).symm⟩
      | add u v hu hv => rw [map_add, smul_add]; exact add_mem hu hv
    have hmem : a • (LinearMap.ker φ).subtype.baseChange W z₀ ∈ LinearMap.range (ψ.baseChange W) :=
      Submodule.span_induction
        (p := fun a _ ↦ a • (LinearMap.ker φ).subtype.baseChange W z₀ ∈
          LinearMap.range (ψ.baseChange W))
        (fun a hmem ↦ by obtain ⟨k, hk, rfl⟩ := hmem; exact hgen k hk z₀) (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [add_smul]; exact add_mem hu hv)
        (fun c _ _ hu ↦ by rw [smul_assoc]; exact Submodule.smul_mem _ c hu) ha
    rw [hz'] at hmem; obtain ⟨t, ht⟩ := hmem
    refine ⟨e_r.symm t, ?_⟩
    simp only [ψW, LinearMap.comp_apply, LinearEquiv.coe_coe, e_r.apply_symm_apply, ht, ← map_smul,
      e_n.symm_apply_apply]

variable {W : Type w} [CommRing W] [Algebra V W]

private theorem IsAlmostFaithfullyFlat.exists_fg_ideal_mul_smul_top_le
    (hW : S.IsAlmostFaithfullyFlat W) {M : Type v} [AddCommGroup M] [_root_.Module V M]
    {J : Ideal V} {Q : Submodule W (W ⊗[V] M)} (hQfg : Q.FG)
    (hJQ : J.map (algebraMap V W) • (⊤ : Submodule W (W ⊗[V] M)) ≤ Q) :
    ∃ P : Submodule V M, P.FG ∧ (S.ideal * J) • (⊤ : Submodule V M) ≤ P := by
  classical
  obtain ⟨s, rfl⟩ := hQfg
  obtain ⟨P, hPfg, hs⟩ := Submodule.exists_fg_le_subset_range_rTensor_subtype
    (TensorProduct.comm V W M '' (s : Set (W ⊗[V] M))) (s.finite_toSet.image _)
  have hQP : Submodule.span W (s : Set (W ⊗[V] M)) ≤ LinearMap.range (P.subtype.baseChange W) :=
    Submodule.span_le.mpr fun x hx ↦ by
      obtain ⟨y, hy⟩ := hs ⟨x, hx, rfl⟩
      exact ⟨TensorProduct.comm V P W y, (TensorProduct.comm V W M).injective <|
        (LinearMap.congr_fun (by ext; rfl :
          ((TensorProduct.comm V W M).toLinearMap ∘ₗ (P.subtype.baseChange W).restrictScalars V) ∘ₗ
            (TensorProduct.comm V P W).toLinearMap = P.subtype.rTensor W) y).trans hy⟩
  refine ⟨P, hPfg, ?_⟩
  rw [Submodule.mul_smul]
  refine Submodule.smul_le.mpr fun ε hε _ hx ↦ Submodule.smul_induction_on hx
    (fun j hj m _ ↦ ?_) fun _ _ hu hv ↦ by rw [smul_add]; exact add_mem hu hv
  let μ : (M ⧸ P) →ₗ[V] (M ⧸ P) := LinearMap.lsmul V (M ⧸ P) j
  have hcomp_mkQ : P.mkQ.lTensor W ∘ₗ (P.subtype.baseChange W).restrictScalars V = 0 := by
    rw [LinearMap.restrictScalars_baseChange, ← LinearMap.lTensor_comp,
      LinearMap.range_le_ker_iff.mp (by rw [Submodule.ker_mkQ, Submodule.range_subtype]),
      LinearMap.lTensor_zero]
  have hμW : μ.lTensor W = 0 := TensorProduct.ext' fun w c ↦ by
    obtain ⟨y, rfl⟩ := P.mkQ_surjective c
    obtain ⟨t, ht⟩ := hQP (hJQ (Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hj)
      Submodule.mem_top : algebraMap V W j • (w ⊗ₜ[V] y) ∈ _))
    change w ⊗ₜ[V] (j • P.mkQ y) = 0
    have hwy : w ⊗ₜ[V] (j • P.mkQ y) = P.mkQ.lTensor W (algebraMap V W j • (w ⊗ₜ[V] y)) := by
      rw [algebraMap_smul, ← tmul_smul, LinearMap.lTensor_tmul, map_smul]
    rw [hwy, ← ht]; exact LinearMap.congr_fun hcomp_mkQ t
  have hker_top : LinearMap.ker ((LinearMap.range μ).subtype.lTensor W) = ⊤ := eq_top_iff.mpr
    fun z _ ↦ by
      obtain ⟨u, rfl⟩ := LinearMap.lTensor_surjective W (LinearMap.surjective_rangeRestrict μ) z
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      change μ.lTensor W u = 0; rw [hμW, LinearMap.zero_apply]
  have hrange : S.IsAlmostZero (LinearMap.range μ) := hW.of_tensorProduct_isAlmostZero <|
    ((LinearEquiv.ofEq _ _ hker_top ≪≫ₗ Submodule.topEquiv).isAlmostZero_iff S).mp
      (hW.isAlmostFlat.ker_lTensor (LinearMap.range μ).injective_subtype)
  have hmk : ε • (j • P.mkQ m) = 0 := congrArg Subtype.val
    (hrange.smul_eq_zero hε ⟨μ (P.mkQ m), LinearMap.mem_range_self μ (P.mkQ m)⟩)
  rwa [← map_smul, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk

/-- **Descent of `AlmostFG`**: `W ⊗[V] N` is almost finitely generated over `S.baseChange W` if and
only if `N` is almost finitely generated over `S`. -/
theorem IsAlmostFaithfullyFlat.almostFG_baseChange_iff
    (hW : S.IsAlmostFaithfullyFlat W) (N : Type v) [AddCommGroup N] [_root_.Module V N] :
    (S.baseChange W).AlmostFG (W ⊗[V] N) ↔ S.AlmostFG N := by
  refine ⟨fun hWN ↦ almostFG_iff_exists_fg.mpr fun m₀ hm₀ hm₀fg ↦ ?_, fun hN ↦ hN.baseChange W⟩
  obtain ⟨K, hKfg, hK, hm₀K⟩ :=
    Ideal.exists_fg_le_pow_of_isIdempotentElem S.isIdempotentElem hm₀fg hm₀ 2
  obtain ⟨Q, hQfg, hKQ⟩ := (almostFG_iff_exists_fg.mp hWN) (K.map (algebraMap V W))
    (S.baseChange_ideal W ▸ Ideal.map_mono hK) (hKfg.map _)
  obtain ⟨P, hPfg, hSP⟩ := hW.exists_fg_ideal_mul_smul_top_le hQfg hKQ
  exact ⟨P, hPfg,
    (Submodule.smul_mono_left (hm₀K.trans (by rw [sq]; exact Ideal.mul_mono_left hK))).trans hSP⟩

/-- **Descent of `AlmostFP`**: `W ⊗[V] N` is almost finitely presented over `S.baseChange W` if and
only if `N` is almost finitely presented over `S`. -/
theorem IsAlmostFaithfullyFlat.almostFP_baseChange_iff
    (hW : S.IsAlmostFaithfullyFlat W) (N : Type v) [AddCommGroup N] [_root_.Module V N] :
    (S.baseChange W).AlmostFP (W ⊗[V] N) ↔ S.AlmostFP N := by
  refine ⟨fun hWN ↦ ?_, fun hN ↦ hN.baseChange W⟩
  have hN_fg : S.AlmostFG N := (hW.almostFG_baseChange_iff N).mp hWN.almostFG
  refine almostFP_iff_exists_fg_ker.mpr fun m₀ hm₀ hm₀fg ↦ ?_
  obtain ⟨K, hKfg, hK, hm₀K⟩ :=
    Ideal.exists_fg_le_pow_of_isIdempotentElem S.isIdempotentElem hm₀fg hm₀ 6
  obtain ⟨n, φ, hφ⟩ := almostFG_iff.mp hN_fg K hK hKfg
  let e_n := (TensorProduct.piScalarRight V W W (Fin n)).symm
  let φW : (Fin n → W) →ₗ[W] W ⊗[V] N := φ.baseChange W ∘ₗ e_n.toLinearMap
  have hKW : K.map (algebraMap V W) ≤ (S.baseChange W).ideal :=
    S.baseChange_ideal W ▸ Ideal.map_mono hK
  have hKWfg : (K.map (algebraMap V W)).FG := hKfg.map _
  have hφW_coker : K.map (algebraMap V W) • (⊤ : Submodule W (W ⊗[V] N)) ≤ LinearMap.range φW := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
    exact ideal_map_smul_top_le_range_baseChange hφ
  obtain ⟨L_W, hLW_le, hLW_fg, hK3_LW⟩ :=
    hWN.exists_fg_smul_ker_le hKWfg hKW hKWfg φW hφW_coker
  let Q_sub : Submodule W (W ⊗[V] (Fin n → V)) := L_W.map e_n.toLinearMap
  have hKQ_range : K.map (algebraMap V W) • Q_sub ≤
      LinearMap.range ((LinearMap.ker φ).subtype.baseChange W) :=
    Submodule.smul_le.mpr fun b hb y ⟨x, hx, hy⟩ ↦
      exists_ker_subtype_baseChange_eq_smul hφ (hy ▸ hLW_le hx) hb
  obtain ⟨t, ρ, hρ⟩ :=
    (Submodule.fg_iff_exists_fin_linearMap _ _).mp
      (Submodule.FG.smul hKWfg (hLW_fg.map e_n.toLinearMap))
  obtain ⟨χ, hχ⟩ := exists_comp_eq_of_range_le (b := (LinearMap.ker φ).subtype.baseChange W)
    (a := ρ) (hρ ▸ hKQ_range)
  have hker_sub : (S.baseChange W).IsAlmostZero
      (LinearMap.ker ((LinearMap.ker φ).subtype.baseChange W)) := by
    rw [BasicSetup.isAlmostZero_ker_baseChange_iff (f := (LinearMap.ker φ).subtype.baseChange W),
      LinearMap.restrictScalars_baseChange]
    exact hW.isAlmostFlat.ker_lTensor (LinearMap.ker φ).injective_subtype
  have hK5_Q₀ : (K ^ 5).map (algebraMap V W) • (⊤ : Submodule W (W ⊗[V] LinearMap.ker φ)) ≤
      LinearMap.range χ := by
    have hpow : (K ^ 5).map (algebraMap V W) = K.map (algebraMap V W) *
        (K.map (algebraMap V W) * (K.map (algebraMap V W) * K.map (algebraMap V W) ^ 2)) := by
      rw [Ideal.map_pow]; ring
    rw [hpow, Submodule.mul_smul, Submodule.mul_smul]
    refine Submodule.smul_le.mpr fun a ha _ hx ↦ Submodule.smul_induction_on hx
      (fun b hb z hz4 ↦ ?_) fun _ _ hu hv ↦ by rw [smul_add]; exact add_mem hu hv
    have hz_im : ((LinearMap.ker φ).subtype.baseChange W) z ∈
        (K.map (algebraMap V W) * K.map (algebraMap V W) ^ 2) • LinearMap.ker (φ.baseChange W) :=
      Submodule.smul_induction_on hz4 (fun c hc w _ ↦ by
          rw [map_smul]; refine Submodule.smul_mem_smul hc ?_
          rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
            LinearMap.comp_ker_subtype, LinearMap.baseChange_zero, LinearMap.zero_apply])
        fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv
    have hker_e : LinearMap.ker (φ.baseChange W) = (LinearMap.ker φW).map e_n.toLinearMap := by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, φW, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      exact ⟨fun hy ↦ ⟨e_n.symm y, by simpa using hy, e_n.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx⟩
    rw [hker_e, ← Submodule.map_smul''] at hz_im
    obtain ⟨v, hv⟩ : ((LinearMap.ker φ).subtype.baseChange W) (b • z) ∈ LinearMap.range ρ := by
      rw [hρ, map_smul]; exact Submodule.smul_mem_smul hb (Submodule.map_mono hK3_LW hz_im)
    have hdiff : b • z - χ v ∈ LinearMap.ker ((LinearMap.ker φ).subtype.baseChange W) := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hχ, hv, sub_self]
    have haz : a • (b • z - χ v) = 0 :=
      congrArg Subtype.val (hker_sub.smul_eq_zero (hKW ha) ⟨_, hdiff⟩)
    rw [smul_sub, sub_eq_zero] at haz
    exact ⟨a • v, by rw [map_smul, haz]⟩
  obtain ⟨P₀, hP₀_fg, hSP₀⟩ := hW.exists_fg_ideal_mul_smul_top_le
    ((Submodule.fg_iff_exists_fin_linearMap _ _).mpr ⟨t, χ, rfl⟩) hK5_Q₀
  refine ⟨n, φ, (Submodule.smul_mono_left (hm₀K.trans (Ideal.pow_le_self (by norm_num)))).trans hφ,
    P₀.map (LinearMap.ker φ).subtype, Submodule.map_subtype_le _ _, hP₀_fg.map _, ?_⟩
  let topK : Submodule V (LinearMap.ker φ) := ⊤
  calc m₀ • LinearMap.ker φ
      ≤ (S.ideal * K ^ 5) • LinearMap.ker φ :=
        Submodule.smul_mono_left (hm₀K.trans (by rw [pow_succ']; exact Ideal.mul_mono_left hK))
    _ = ((S.ideal * K ^ 5) • topK).map (LinearMap.ker φ).subtype := by
        rw [Submodule.map_smul'', Submodule.map_subtype_top]
    _ ≤ P₀.map (LinearMap.ker φ).subtype := Submodule.map_mono hSP₀

end FinitenessBaseChangeAndDescent

/-! ### Nontrivial separation witnesses -/

section SeparationWitnesses

/-- Over `classical ℤ = (ℤ, ℤ)`, `ℚ` is almost flat without being almost faithful. -/
theorem isAlmostFlat_classical_int_rat_and_not_isAlmostFaithful :
    (classical ℤ).IsAlmostFlat ℚ ∧ ¬ (classical ℤ).IsAlmostFaithful ℚ := by
  refine ⟨(isAlmostFlat_classical_iff (V := ℤ) (M := ℚ)).mpr inferInstance, fun hfaith ↦ ?_⟩
  have hsub : Subsingleton (ℚ ⊗[ℤ] ZMod 2) := ⟨fun x y ↦ by
    suffices h0 : ∀ z : ℚ ⊗[ℤ] ZMod 2, z = 0 from (h0 x).trans (h0 y).symm
    intro z; induction z using TensorProduct.inductionOn with
    | tmul q a =>
      have hq : q = (2 : ℤ) • (q / 2) := by change q = (2 : ℚ) * (q / 2); ring
      have h2a : (2 : ℤ) • a = 0 := by
        have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
        rw [zsmul_eq_mul, h2, zero_mul]
      rw [hq, smul_tmul, h2a, tmul_zero]
    | add u v hu hv => rw [hu, hv, add_zero]⟩
  exact not_subsingleton (ZMod 2) <| isAlmostZero_classical_iff.mp <|
    hfaith.of_tensorProduct_isAlmostZero ((classical ℤ).isAlmostZero_of_subsingleton)

/-- Over `classical ℤ = (ℤ, ℤ)`, `ℤ × ZMod 2` is almost faithful without being almost flat. -/
theorem isAlmostFaithful_classical_int_prod_zmod_two_and_not_isAlmostFlat :
    (classical ℤ).IsAlmostFaithful (ℤ × ZMod 2) ∧ ¬ (classical ℤ).IsAlmostFlat (ℤ × ZMod 2) := by
  refine ⟨(isAlmostFaithful_iff (S := classical ℤ)).mpr fun N _ _ hN ↦ ?_, fun hflat ↦ ?_⟩
  · rw [isAlmostZero_classical_iff] at hN ⊢
    let proj : (ℤ × ZMod 2) ⊗[ℤ] N →ₗ[ℤ] N :=
      (TensorProduct.lid ℤ N).toLinearMap ∘ₗ (LinearMap.fst ℤ ℤ (ZMod 2)).rTensor N
    have hsurj : Function.Surjective proj := fun n ↦ ⟨(1, 0) ⊗ₜ[ℤ] n, by
      change TensorProduct.lid ℤ N ((1 : ℤ) ⊗ₜ[ℤ] n) = n
      exact (TensorProduct.lid_tmul _ _).trans (DistribMulAction.toMulAction.one_smul n)⟩
    exact hsurj.subsingleton
  · have : _root_.Module.Flat ℤ (ZMod 2) :=
      (isAlmostFlat_classical_iff (V := ℤ) (M := ZMod 2)).mp
        (((isAlmostFlat_prod_iff (classical ℤ)).mp hflat).2)
    exact one_ne_zero (_root_.Module.Flat.isSMulRegular_of_isRegular
      (IsRegular.of_ne_zero (by decide : (2 : ℤ) ≠ 0))
      (by decide : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • 0))

/-- Over `classical ℤ = (ℤ, ℤ)`, `ℚ` is not almost faithfully flat. -/
theorem not_isAlmostFaithfullyFlat_classical_int_rat :
    ¬ (classical ℤ).IsAlmostFaithfullyFlat ℚ :=
  fun h ↦ isAlmostFlat_classical_int_rat_and_not_isAlmostFaithful.2 h.isAlmostFaithful

/-- Over `classical ℤ = (ℤ, ℤ)`, `ℤ × ZMod 2` is not almost faithfully flat. -/
theorem not_isAlmostFaithfullyFlat_classical_int_prod_zmod_two :
    ¬ (classical ℤ).IsAlmostFaithfullyFlat (ℤ × ZMod 2) :=
  fun h ↦ isAlmostFaithful_classical_int_prod_zmod_two_and_not_isAlmostFlat.2 h.isAlmostFlat

/-- Over `classical ℤ = (ℤ, ℤ)`, `ZMod 2` is not almost faithfully flat. -/
theorem not_isAlmostFaithfullyFlat_classical_int_zmod_two :
    ¬ (classical ℤ).IsAlmostFaithfullyFlat (ZMod 2) := fun h ↦
  isAlmostFaithful_classical_int_prod_zmod_two_and_not_isAlmostFlat.2 <|
    (isAlmostFlat_prod_iff (classical ℤ)).mpr
      ⟨isAlmostFlat_of_flat (classical ℤ), h.isAlmostFlat⟩

section RootSetupWitnesses

/-- In a compatible system of `p`-power roots `ϖ (n + 1) ^ p = ϖ n`, if `ϖ 0` is regular on `V`
then every root `ϖ n` is regular on `V`. -/
theorem isSMulRegular_root_of_zero {V : Type*} [CommMonoid V] {p : ℕ} {ϖ : ℕ → V}
    (hϖ : ∀ n, ϖ (n + 1) ^ p = ϖ n) (hreg : IsSMulRegular V (ϖ 0)) (n : ℕ) :
    IsSMulRegular V (ϖ n) := by
  obtain ⟨c, hc⟩ := TauCeti.dvd_of_compatible_roots hϖ (Nat.zero_le n)
  exact IsSMulRegular.of_mul (a := c) (by rwa [mul_comm, ← hc])

variable {V : Type u} [CommRing V] {p : ℕ} (hp : 2 ≤ p) {ϖ : ℕ → V}
  (hϖ : ∀ n, ϖ (n + 1) ^ p = ϖ n)

/-- Over `ofCompatibleRoots hp hϖ` with `¬ IsUnit (ϖ 0)`, `V ⧸ m` is nontrivial. -/
theorem nontrivial_quotient_ofCompatibleRoots_ideal (hnu : ¬ IsUnit (ϖ 0)) :
    Nontrivial (V ⧸ (ofCompatibleRoots hp hϖ).ideal) := by
  rw [Submodule.Quotient.nontrivial_iff, ne_eq, Ideal.eq_top_iff_one,
    mem_ofCompatibleRoots_ideal hp hϖ]
  rintro ⟨n, hn⟩
  have hpow : ϖ n ^ p ^ n = ϖ 0 := by
    simpa only [Perfection.coeffMonoidHom_mk, zero_add] using
      Perfection.coeffMonoidHom_pow_p_pow' (⟨ϖ, hϖ⟩ : Perfection V p) 0 n
  exact hnu (hpow ▸ (isUnit_of_dvd_one hn).pow _)

/-- Over `ofCompatibleRoots hp hϖ`, `V ⧸ m` is almost flat. -/
theorem isAlmostFlat_quotient_ofCompatibleRoots_ideal :
    (ofCompatibleRoots hp hϖ).IsAlmostFlat (V ⧸ (ofCompatibleRoots hp hϖ).ideal) :=
  (ofCompatibleRoots hp hϖ).isAlmostZero_quotient.isAlmostFlat

/-- Over `ofCompatibleRoots hp hϖ` with `ϖ 0` a non-unit non-zerodivisor, `V ⧸ m` is not flat. -/
theorem not_flat_quotient_ofCompatibleRoots_ideal (hreg : IsSMulRegular V (ϖ 0))
    (hnu : ¬ IsUnit (ϖ 0)) :
    ¬ _root_.Module.Flat V (V ⧸ (ofCompatibleRoots hp hϖ).ideal) := fun _ ↦ by
  let Q := V ⧸ (ofCompatibleRoots hp hϖ).ideal
  have := nontrivial_quotient_ofCompatibleRoots_ideal hp hϖ hnu
  have hkill : algebraMap V Q (ϖ 0) • (1 : Q) = algebraMap V Q (ϖ 0) • (0 : Q) := by
    rw [smul_zero, ← IsScalarTower.algebraMap_smul Q]
    exact (ofCompatibleRoots hp hϖ).isAlmostZero_quotient.smul_eq_zero
      (root_mem_ofCompatibleRoots_ideal hp hϖ 0) 1
  exact one_ne_zero (hreg.of_flat (S := Q) hkill)

/-- Over `ofCompatibleRoots hp hϖ` with `ϖ 0` a non-unit non-zerodivisor, `V ⧸ Ideal.span {ϖ 0}`
is not almost flat. -/
theorem not_isAlmostFlat_quotient_span_root_zero (hreg : IsSMulRegular V (ϖ 0))
    (hnu : ¬ IsUnit (ϖ 0)) :
    ¬ (ofCompatibleRoots hp hϖ).IsAlmostFlat (V ⧸ Ideal.span {ϖ 0}) := fun hflat ↦ by
  let I := Ideal.span {ϖ 0}
  let Q := V ⧸ I
  let e : V ≃ₗ[V] I := LinearEquiv.ofInjective (LinearMap.toSpanSingleton V V (ϖ 0))
    (fun a b h ↦ hreg (by simpa [mul_comm] using h)) ≪≫ₗ
    LinearEquiv.ofEq _ I (by ext x; simp [I, Ideal.mem_span_singleton', smul_eq_mul])
  let z : I ⊗[V] Q := e 1 ⊗ₜ[V] (1 : Q)
  have hz : z ∈ LinearMap.ker (I.subtype.rTensor Q) := by
    have he1 : (e 1 : V) = ϖ 0 := by change (1 : V) • ϖ 0 = ϖ 0; exact one_smul V (ϖ 0)
    have hq0 : ϖ 0 • (1 : Q) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [LinearMap.mem_ker, LinearMap.rTensor_tmul, Submodule.coe_subtype, he1, ← mul_one (ϖ 0),
      ← smul_eq_mul, smul_tmul, hq0, tmul_zero]
  have hz1 : ϖ 1 • z = 0 := congrArg Subtype.val <|
    (hflat.ker_rTensor I.injective_subtype).smul_eq_zero
      (root_mem_ofCompatibleRoots_ideal hp hϖ 1) ⟨z, hz⟩
  have hq : Ideal.Quotient.mk I (ϖ 1) = 0 := by
    have h := congrArg ((TensorProduct.lid V Q).toLinearMap ∘ₗ (e.symm.rTensor Q).toLinearMap) hz1
    simp only [z, map_smul, map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.rTensor_tmul, e.symm_apply_apply, TensorProduct.lid_tmul, one_smul] at h
    rwa [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq] at h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  have h1 : ϖ 1 * (ϖ 1 ^ m * c) = 1 := isSMulRegular_root_of_zero hϖ hreg 1 <| by
    change ϖ 1 * (ϖ 1 * (ϖ 1 ^ m * c)) = ϖ 1 * 1
    calc ϖ 1 * (ϖ 1 * (ϖ 1 ^ m * c)) = ϖ 1 ^ (m + 2) * c := by ring
      _ = ϖ 0 * c := by rw [hϖ 0]
      _ = ϖ 1 * 1 := by rw [← hc, mul_one]
  exact hnu (hϖ 0 ▸ (IsUnit.of_mul_eq_one _ h1).pow _)

/-- Bundled root-setup separation witnesses for `ofCompatibleRoots hp hϖ`. -/
theorem ofCompatibleRoots_separation_witnesses (hreg : IsSMulRegular V (ϖ 0))
    (hnu : ¬ IsUnit (ϖ 0)) :
    Nontrivial (V ⧸ (ofCompatibleRoots hp hϖ).ideal) ∧
      (ofCompatibleRoots hp hϖ).IsAlmostFlat (V ⧸ (ofCompatibleRoots hp hϖ).ideal) ∧
      ¬ _root_.Module.Flat V (V ⧸ (ofCompatibleRoots hp hϖ).ideal) ∧
      ¬ (ofCompatibleRoots hp hϖ).IsAlmostFlat (V ⧸ Ideal.span {ϖ 0}) :=
  ⟨nontrivial_quotient_ofCompatibleRoots_ideal hp hϖ hnu,
    isAlmostFlat_quotient_ofCompatibleRoots_ideal hp hϖ,
    not_flat_quotient_ofCompatibleRoots_ideal hp hϖ hreg hnu,
    not_isAlmostFlat_quotient_span_root_zero hp hϖ hreg hnu⟩

end RootSetupWitnesses

/-- Unconditional concrete compatible-root separation witness over `AddMonoidAlgebra ℤ ℚ≥0`. -/
theorem exists_compatible_roots_separation_witness :
    ∃ (V : Type) (_ : CommRing V) (ϖ : ℕ → V) (hϖ : ∀ n, ϖ (n + 1) ^ 2 = ϖ n),
      IsSMulRegular V (ϖ 0) ∧ ¬ IsUnit (ϖ 0) ∧
      Nontrivial (V ⧸ (ofCompatibleRoots (le_refl 2) hϖ).ideal) ∧
      (ofCompatibleRoots (le_refl 2) hϖ).IsAlmostFlat
        (V ⧸ (ofCompatibleRoots (le_refl 2) hϖ).ideal) ∧
      ¬ _root_.Module.Flat V (V ⧸ (ofCompatibleRoots (le_refl 2) hϖ).ideal) ∧
      ¬ (ofCompatibleRoots (le_refl 2) hϖ).IsAlmostFlat (V ⧸ Ideal.span {ϖ 0}) := by
  let V := AddMonoidAlgebra ℤ ℚ≥0
  let ϖ : ℕ → V := fun n ↦ AddMonoidAlgebra.single ((2 : ℚ≥0) ^ n)⁻¹ 1
  have hϖ : ∀ n, ϖ (n + 1) ^ 2 = ϖ n := fun n ↦ by
    dsimp only [ϖ]; rw [sq, AddMonoidAlgebra.single_mul_single]; congr 1
    rw [pow_succ, mul_inv, ← mul_add, show (2 : ℚ≥0)⁻¹ + 2⁻¹ = 1 by norm_num, mul_one]
  have hne0 : ϖ 0 ≠ 0 := by rw [ne_eq, AddMonoidAlgebra.single_eq_zero]; exact one_ne_zero
  have hreg : IsSMulRegular V (ϖ 0) := (IsRegular.of_ne_zero hne0).left
  have hnu : ¬ IsUnit (ϖ 0) := by
    rintro ⟨u, hu⟩
    have h1 : (ϖ 0 * u.inv).coeff 0 = (1 : V).coeff 0 := by rw [← hu, Units.val_inv]
    have h0 : (ϖ 0 * u.inv).coeff 0 = 0 := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hxy : x + y = 0
      · have hx0 := (add_eq_zero.mp hxy).1; subst hx0
        exact absurd (Finsupp.mem_support_iff.mp hx) (by simp [ϖ])
      · simp [hxy]
    rw [h0, show (1 : V).coeff 0 = 1 by simp] at h1; exact zero_ne_one h1
  exact ⟨V, inferInstance, ϖ, hϖ, hreg, hnu,
    ofCompatibleRoots_separation_witnesses (le_refl 2) hϖ hreg hnu⟩

end SeparationWitnesses

end TauCeti.Almost.BasicSetup
