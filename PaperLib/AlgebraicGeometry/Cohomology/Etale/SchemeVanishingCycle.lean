/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct
public import PaperLib.AlgebraicGeometry.EtaleCohomology.EtalePoincareTrace
public import PaperLib.AlgebraicGeometry.VanishingCycles.PicardLefschetz.MilnorLatticeMonodromy
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.PicardLefschetz
public import PaperLib.NumberTheory.GaloisRepresentations.DworkMonodromy.SymplecticTransvection

/-!
# Odd-Fiber Nodal Picard–Lefschetz Monodromy, Parabolic Cohomology, and Self-Duality

Formalizes odd-fiber Lefschetz-pencil monodromy over `PaperLib`'s `ellAdicCohom ℓ` framework under
standard Lean axioms: nodal transvections and Galois similitude transport, reduced vanishing
symplectic forms, parabolic `H^1(ℙ¹_Ω, j_* ·)` isolation and canonical Poincaré pairing with
similitude transport, `q^{2m}` self-duality purity upgrade, and ground/sharpness witnesses.
-/
public section
noncomputable section
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
open CategoryTheory NumberTheory.GaloisRepresentations.SymplecticTransvection
open LinearMap (BilinForm)
open scoped BigOperators TensorProduct
private lemma exists_bilin_ne_zero_right {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ω : BilinForm K V} (hN : ω.Nondegenerate) {y : V} (hy : y ≠ 0) : ∃ x, ω x y ≠ 0 := by
  by_contra! h; exact hy (hN.2 y h)
private lemma plSign_cast_ne_zero {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (PaperLib.AlgebraicGeometry.PicardLefschetz.plSign n : K) ≠ 0 := fun h0 ↦
  one_ne_zero (by
    have hsq : (PaperLib.AlgebraicGeometry.PicardLefschetz.plSign n : K) ^ 2 = 1 := by
      exact_mod_cast PaperLib.AlgebraicGeometry.PicardLefschetz.plSign_sq n
    linear_combination -hsq + (PaperLib.AlgebraicGeometry.PicardLefschetz.plSign n : K) * h0)
private lemma nondeg_bijective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {B : BilinForm K V} (hN : B.Nondegenerate) :
    Function.Bijective B ∧ Function.Bijective B.flip := by
  have hl : Function.Injective B := fun x y hxy ↦ sub_eq_zero.mp <| hN.1 (x - y) fun w ↦ by
    rw [B.sub_left, LinearMap.congr_fun hxy w, sub_self]
  have hr : Function.Injective B.flip := fun x y hxy ↦ sub_eq_zero.mp <| hN.2 (x - y) fun w ↦ by
    rw [B.sub_right, show B w x = B w y from LinearMap.congr_fun hxy w, sub_self]
  have hf := (Subspace.dual_finrank_eq (K := K) (V := V)).symm
  exact ⟨⟨hl, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp hl⟩,
    ⟨hr, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp hr⟩⟩
private lemma spTransvection_range_eq_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ω : BilinForm K V} (hAlt : ω.IsAlt) {δ : V} {c : K} (hc : c ≠ 0) (hu : ∃ u, ω u δ ≠ 0) :
    LinearMap.range (((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[K] V).toLinearMap -
      LinearMap.id) = K ∙ δ :=
  le_antisymm (by
    rintro _ ⟨v, rfl⟩; simp only [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
      spTransvection_apply, LinearMap.id_apply, add_sub_cancel_left, ← mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self δ))
    (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <| let ⟨v₀, hv₀⟩ := hu;
      ⟨(c * ω v₀ δ)⁻¹ • v₀, by
        simp only [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, spTransvection_apply,
          LinearMap.id_apply, add_sub_cancel_left, ω.smul_left, ← mul_smul]
        rw [show c * ((c * ω v₀ δ)⁻¹ * ω v₀ δ) = 1 by field_simp, one_smul]⟩)

/-! ### Section 1: Odd-Fiber `ellAdicCohom ℓ` Symplectic Form & Nodal Transvection -/
section OddFiberSymplecticPicardLefschetz
open AlgebraicGeometry.EtaleCohomology PaperLib.AlgebraicGeometry.PicardLefschetz
open NumberTheory.GaloisRepresentations.PicardLefschetz
/-- A skew-symmetric bilinear form over a field of characteristic not `2` is alternating. -/
theorem isAlt_of_skew_symm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h2 : (2 : K) ≠ 0) (ω : BilinForm K V) (hskew : ∀ u v : V, ω v u = -ω u v) : ω.IsAlt :=
  fun x ↦ (mul_eq_zero.mp (by linear_combination hskew x x : (2 : K) * ω x x = 0)).resolve_left h2
/-- Mod-`ℓ^a` Poincaré trace pairing is skew-symmetric in odd middle degree `2 * m - 1`. -/
theorem oddFiber_poincareTrace_skew {ℓ a m : ℕ} {H : ℕ → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod (ℓ ^ a)) (H i)] (_ : 1 ≤ m)
    (A : GradedCupAlgebra (ZMod (ℓ ^ a)) H)
    (T : FundamentalTraceForm (ZMod (ℓ ^ a)) A.toCompactCupModule (2 * m - 1))
    (x y : H (2 * m - 1)) :
    T.trace (A.cup (2 * m - 1) (2 * m - 1) (2 * (2 * m - 1)) (two_mul (2 * m - 1)).symm x y) =
      -T.trace (A.cup (2 * m - 1) (2 * m - 1) (2 * (2 * m - 1))
        (two_mul (2 * m - 1)).symm y x) :=
  PoincareTracePairing.eval_middle_skew_of_odd A T ⟨m - 1, by omega⟩ x y
variable {ℓ : ℕ} [Fact ℓ.Prime] {R : CommRingCat} {Ω : Type} [CommRing Ω] [Algebra R Ω]
/-- `(T - id)^2 = 0` for any symplectic transvection `spTransvection ω hAlt δ c`. -/
theorem spTransvection_sub_id_sq_eq_zero {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] (ω : BilinForm S V) (hAlt : ω.IsAlt) (δ : V) (c : S) :
    (((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[S] V).toLinearMap -
      LinearMap.id) ^ 2 = 0 :=
  (show ((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[S] V).toLinearMap =
    symplecticPLTransvection ω δ c from LinearMap.ext fun _ ↦ rfl) ▸
      symplecticPLTransvection_sub_id_sq_eq_zero ω hAlt δ c
/-- Exact kernel `ker (T - id) = (K ∙ δ)^⊥` and range `range (T - id) = K ∙ δ` (`c ≠ 0`). -/
theorem ker_and_range_spTransvection_sub_id {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : BilinForm K V) (hAlt : ω.IsAlt) (δ : V) {c : K} (hc : c ≠ 0) :
    LinearMap.ker (((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[K] V).toLinearMap -
      LinearMap.id) = ω.orthogonal (K ∙ δ) ∧
    (ω.Nondegenerate → δ ≠ 0 →
      LinearMap.range (((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[K] V).toLinearMap -
        LinearMap.id) = K ∙ δ) := by
  refine ⟨?_, fun hN hδ ↦ spTransvection_range_eq_span hAlt hc (exists_bilin_ne_zero_right hN hδ)⟩
  ext v; change ((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[K] V) v - v = 0 ↔ _
  rw [spTransvection_apply, add_sub_cancel_left, BilinForm.mem_orthogonal_iff]
  refine ⟨fun hv w hw ↦ ?_, fun hv ↦ by
    rw [hAlt.isRefl _ _ (hv δ (Submodule.mem_span_singleton_self δ)), zero_smul, smul_zero]⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw; by_cases hδ : δ = 0; · simp [hδ]
  have hvδ := (mul_eq_zero.mp ((smul_eq_zero.mp (by simpa [← mul_smul] using hv)).resolve_right
    hδ)).resolve_left hc
  change ω (r • δ) v = 0; rw [ω.smul_left, hAlt.isRefl _ _ hvδ, mul_zero]
/-- Similitude conjugation for any `φ : V ≃ₗ[K] V` scaling `ω` by `μ ≠ 0`. -/
theorem conj_spTransvection_of_similitude {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : BilinForm K V) (hAlt : ω.IsAlt) (φ : V ≃ₗ[K] V) {μ : K} (hμ : μ ≠ 0)
    (hsim : ∀ u v : V, ω (φ u) (φ v) = μ * ω u v) (δ : V) (c : K) :
    φ.toLinearMap ∘ₗ ((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[K] V).toLinearMap ∘ₗ
        φ.symm.toLinearMap =
      ((spTransvection ω hAlt (φ δ) (μ⁻¹ * c) : SymplecticAut ω) : V ≃ₗ[K] V).toLinearMap := by
  ext x
  have hx : ω (φ.symm x) δ = μ⁻¹ * ω x (φ δ) :=
    (eq_inv_mul_iff_mul_eq₀ hμ).mpr (by simpa [φ.apply_symm_apply] using (hsim (φ.symm x) δ).symm)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, spTransvection_apply, map_add,
    map_smul, hx, ← mul_smul]; rw [φ.apply_symm_apply, mul_left_comm, mul_assoc]
end OddFiberSymplecticPicardLefschetz
/-! ### Section 2: Vanishing Subspaces, Reduced Symplectic Form, and Stabilizing Monodromy -/
section VanishingSpaceDefs
/-- Subspace `E = span K S` spanned by a family `S` of vanishing cycles. -/
@[expose] def vanishingSubspace (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Set V) : Submodule K V := Submodule.span K S
/-- Radical `E_rad = E ⊓ E^⊥` inside `V`. -/
@[expose] def svcVanishingRadical {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : BilinForm K V) (S : Set V) : Submodule K V :=
  vanishingSubspace K S ⊓ ω.orthogonal (vanishingSubspace K S)
/-- Preimage of `E^⊥` inside `E = vanishingSubspace K S`. -/
@[expose] def vanishingSubmoduleRadical {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : BilinForm K V) (S : Set V) : Submodule K (vanishingSubspace K S) :=
  (ω.orthogonal (vanishingSubspace K S)).comap (vanishingSubspace K S).subtype
/-- Reduced vanishing space `E_red = E ⧸ E_rad`. -/
abbrev VanishingReduced (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : BilinForm K V) (S : Set V) : Type _ :=
  vanishingSubspace K S ⧸ vanishingSubmoduleRadical ω S
/-- Positive tensor powers `M^{⊗ (m + 1)}` bundled in `ModuleCat K` (`0 ↦ M`). -/
@[expose] def TensorSuccPower (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    ℕ → ModuleCat K
  | 0 => ModuleCat.of K M | m + 1 => ModuleCat.of K ((TensorSuccPower K M m) ⊗[K] M)
/-- Recursive `(LieRingModule, LieModule)` pair on `TensorSuccPower K M m`. -/
@[expose] def tensorLiePair {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :
    ∀ m : ℕ, Σ' (_ : LieRingModule L (TensorSuccPower K M m)),
      LieModule K L (TensorSuccPower K M m)
  | 0 => ⟨(inferInstance : LieRingModule L M), (inferInstance : LieModule K L M)⟩
  | m + 1 =>
    let p := tensorLiePair (K := K) (L := L) (M := M) m
    let _ : LieRingModule L (TensorSuccPower K M m) := p.1
    let _ : LieModule K L (TensorSuccPower K M m) := p.2
    ⟨(inferInstance : LieRingModule L ((TensorSuccPower K M m) ⊗[K] M)),
      (inferInstance : LieModule K L ((TensorSuccPower K M m) ⊗[K] M))⟩
/-- `LieRingModule` instance on `TensorSuccPower K M m`. -/
instance instLieRingModuleTensorSuccPower {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (m : ℕ) :
    LieRingModule L (TensorSuccPower K M m) := (tensorLiePair (K := K) (L := L) (M := M) m).1
/-- `LieModule` instance on `TensorSuccPower K M m`. -/
instance instLieModuleTensorSuccPower {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (m : ℕ) :
    LieModule K L (TensorSuccPower K M m) := (tensorLiePair (K := K) (L := L) (M := M) m).2
/-- Finite-dimensionality of `TensorSuccPower K M m` when `M` is finite-dimensional. -/
instance instFiniteTensorSuccPower {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] (m : ℕ) : Module.Finite K (TensorSuccPower K M m) := by
  induction m with
  | zero => exact (inferInstance : Module.Finite K M)
  | succ m _ => exact (inferInstance : Module.Finite K ((TensorSuccPower K M m) ⊗[K] M))
end VanishingSpaceDefs
section VanishingReducedForm
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- Geometric monodromy subgroup `G_geo` generated by nodal transvections along `S` at `c`. -/
@[expose] def vanishingMonodromyGroup (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V) (c : K) :
    Subgroup (SymplecticAut ω) := Subgroup.closure {t | ∃ δ ∈ S, t = spTransvection ω hAlt δ c}
/-- Quotient projection `E →ₗ[K] E_red`. -/
@[expose] def vanishingQuotMap (ω : BilinForm K V) (S : Set V) :
    vanishingSubspace K S →ₗ[K] VanishingReduced K ω S := (vanishingSubmoduleRadical ω S).mkQ
/-- Induced alternating bilinear form `ω_red` on `E_red = E ⧸ E_rad`. -/
@[expose] def svcReducedSymplecticForm (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V) :
    BilinForm K (VanishingReduced K ω S) :=
  let E := vanishingSubspace K S; let R₀ := vanishingSubmoduleRadical ω S
  let l := R₀.liftQ (ω.comp E.subtype E.subtype) fun _ hx ↦ LinearMap.ext fun y ↦
    hAlt.isRefl _ _ (BilinForm.mem_orthogonal_iff.mp hx y.1 y.2)
  (R₀.liftQ l.flip fun _ hy ↦ LinearMap.ext fun z ↦
    Submodule.Quotient.induction_on _ z fun x ↦ BilinForm.mem_orthogonal_iff.mp hy x.1 x.2).flip
/-- Evaluation of `svcReducedSymplecticForm` on quotient classes. -/
@[simp] theorem svcReducedSymplecticForm_apply (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V)
    (x y : vanishingSubspace K S) :
    svcReducedSymplecticForm ω hAlt S (vanishingQuotMap ω S x) (vanishingQuotMap ω S y) =
      ω x.1 y.1 := rfl
/-- `svcReducedSymplecticForm` is alternating. -/
theorem svcReducedSymplecticForm_isAlt (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V) :
    (svcReducedSymplecticForm ω hAlt S).IsAlt := fun z ↦
  Submodule.Quotient.induction_on _ z fun x ↦ hAlt x.1
/-- `svcReducedSymplecticForm` is nondegenerate on `E_red`. -/
theorem svcReducedSymplecticForm_nondegenerate (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V) :
    (svcReducedSymplecticForm ω hAlt S).Nondegenerate := by
  have hl : LinearMap.SeparatingLeft (svcReducedSymplecticForm ω hAlt S) := fun z hz ↦ by
    induction z using Submodule.Quotient.induction_on with | H x =>
      exact (Submodule.Quotient.mk_eq_zero _).mpr <| BilinForm.mem_orthogonal_iff.mpr fun w hw ↦
        hAlt.isRefl _ _ (hz (vanishingQuotMap ω S ⟨w, hw⟩))
  exact ⟨hl, fun z hz ↦ hl z fun w ↦ (svcReducedSymplecticForm_isAlt ω hAlt S).isRefl _ _ (hz w)⟩
/-- Subgroup of `SymplecticAut ω` stabilizing `E` setwise. -/
@[expose] def stabilizingSymplecticSubgroup (ω : BilinForm K V) (E : Submodule K V) :
    Subgroup (SymplecticAut ω) where
  carrier := {g | ∀ x : V, (g : V ≃ₗ[K] V) x ∈ E ↔ x ∈ E}
  one_mem' _ := Iff.rfl; mul_mem' ha hb x := (ha _).trans (hb x)
  inv_mem' {g} hg x := by
    have h := (hg (((g⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) x)).symm
    rwa [show (g : V ≃ₗ[K] V) (((g⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) x) = x from
      congrArg (fun k : SymplecticAut ω ↦ (k : V ≃ₗ[K] V) x) (mul_inv_cancel g)] at h
/-- Geometric monodromy `G_geo` stabilizes `E = vanishingSubspace K S`. -/
theorem vanishingMonodromyGroup_le_stabilizing (ω : BilinForm K V) (hAlt : ω.IsAlt) (S : Set V)
    (c : K) : vanishingMonodromyGroup ω hAlt S c ≤
      stabilizingSymplecticSubgroup ω (vanishingSubspace K S) := by
  rw [vanishingMonodromyGroup, Subgroup.closure_le]; rintro _ ⟨δ, hδ, rfl⟩ x
  have hm := Submodule.smul_mem (vanishingSubspace K S) c
    (Submodule.smul_mem _ (ω x δ) (Submodule.subset_span hδ))
  exact ⟨fun hx ↦ by
      rw [spTransvection_apply] at hx; simpa using (vanishingSubspace K S).sub_mem hx hm,
    fun hx ↦ by rw [spTransvection_apply]; exact (vanishingSubspace K S).add_mem hx hm⟩
end VanishingReducedForm
/-! ### Section 3: Parabolic `H^1(ℙ¹_Ω, j_* ·)` Isolation of `gr^1` & `q^{2m}` Self-Duality -/
section ParabolicCohomologyAndSelfDuality
open AlgebraicGeometry.EtaleCohomology
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
/-- Ordered partial monodromy product `P_i = T_0 ⋯ T_{i-1}` (`P_0 = 1`, `P_{i+1} = P_i * T_i`). -/
@[expose] def monodromyPrefix {r : ℕ} (T : Fin r → (V ≃ₗ[K] V)) : Fin (r + 1) → (V ≃ₗ[K] V) :=
  Fin.induction (1 : V ≃ₗ[K] V) fun j p ↦ p * T j
private lemma monodromyPrefix_zero {r : ℕ} (T : Fin r → (V ≃ₗ[K] V)) :
    monodromyPrefix T 0 = 1 := Fin.induction_zero _ _
private lemma monodromyPrefix_succ {r : ℕ} (T : Fin r → (V ≃ₗ[K] V)) (j : Fin r) :
    monodromyPrefix T j.succ = monodromyPrefix T j.castSucc * T j := Fin.induction_succ _ _ j
private lemma monodromyPrefix_intertwine {r : ℕ} (T₁ : Fin r → (V ≃ₗ[K] V))
    (T₂ : Fin r → (U ≃ₗ[K] U)) (f : V →ₗ[K] U) (hf : ∀ i x, f (T₁ i x) = T₂ i (f x))
    (k : Fin (r + 1)) : ∀ x : V, f (monodromyPrefix T₁ k x) = monodromyPrefix T₂ k (f x) :=
  Fin.induction (fun _ ↦ by simp [monodromyPrefix_zero]) (fun j ih x ↦ by
    rw [monodromyPrefix_succ, monodromyPrefix_succ]; exact (ih (T₁ j x)).trans (by rw [hf]; rfl)) k
private lemma monodromyPrefix_preserve {r : ℕ} {ω : BilinForm K V}
    (T : Fin r → (V ≃ₗ[K] V)) (hT : ∀ i u v, ω (T i u) (T i v) = ω u v) (k : Fin (r + 1)) :
    ∀ u v : V, ω (monodromyPrefix T k u) (monodromyPrefix T k v) = ω u v :=
  Fin.induction (fun _ _ ↦ by simp [monodromyPrefix_zero])
    (fun j ih u v ↦ by rw [monodromyPrefix_succ]; exact (ih (T j u) (T j v)).trans (hT j u v)) k
private lemma sum_fin_succ_sub {M : Type*} [AddCommGroup M] {r : ℕ} (f : Fin (r + 1) → M) :
    ∑ i : Fin r, (f i.succ - f i.castSucc) = f (Fin.last r) - f 0 :=
  Nat.rec (by simp) (fun _ ih f ↦ by
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun j ↦ f j.castSucc)]; simp [Fin.last]) r f
/-- Parabolic 1-cocycles `Z^1_par(ℙ¹ \ S, M)`: `a_i ∈ range(T_i - id)` and `∑_i P_i(a_i) = 0`. -/
@[expose] def parabolicCocycles {r : ℕ} (T : Fin r → (V ≃ₗ[K] V)) : Submodule K (Fin r → V) where
  carrier := {a | (∀ i, a i ∈ LinearMap.range ((T i).toLinearMap - LinearMap.id)) ∧
    ∑ i : Fin r, monodromyPrefix T i.castSucc (a i) = 0}
  zero_mem' := ⟨fun _ ↦ zero_mem _, by simp⟩
  add_mem' ha hb := ⟨fun i ↦ add_mem (ha.1 i) (hb.1 i), by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, ha.2, hb.2, add_zero]⟩
  smul_mem' c _ ha := ⟨fun i ↦ Submodule.smul_mem _ c (ha.1 i), by
    simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, ha.2, smul_zero]⟩
/-- 1-coboundary map `v ↦ (T_i v - v)_i` for local monodromy operators `T`. -/
@[expose] def parabolicCoboundaryMap {r : ℕ} (T : Fin r → (V ≃ₗ[K] V)) : V →ₗ[K] (Fin r → V) where
  toFun v i := T i v - v
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, map_add]; abel
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, map_smul, smul_sub]; rfl
/-- Parabolic 1-coboundaries `B^1 = range (v ↦ (T_i v - v))`. -/
@[expose] def parabolicCoboundaries {r : ℕ} (T : Fin r → (V ≃ₗ[K] V)) : Submodule K (Fin r → V) :=
  LinearMap.range (parabolicCoboundaryMap T)
/-- Whenever `∏_i T_i = 1`, every 1-coboundary is a parabolic 1-cocycle. -/
theorem parabolicCoboundaries_le_cocycles {r : ℕ} (T : Fin r → (V ≃ₗ[K] V))
    (hprod : monodromyPrefix T (Fin.last r) = 1) :
    parabolicCoboundaries T ≤ parabolicCocycles T := by
  rintro _ ⟨v, rfl⟩; refine ⟨fun i ↦ ⟨v, rfl⟩, ?_⟩
  simp_rw [parabolicCoboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, show ∀ i : Fin r,
    monodromyPrefix T i.castSucc (T i v - v) =
      monodromyPrefix T i.succ v - monodromyPrefix T i.castSucc v from
    fun i ↦ by rw [map_sub, monodromyPrefix_succ]; rfl]
  rw [sum_fin_succ_sub (fun j ↦ monodromyPrefix T j v), hprod, monodromyPrefix_zero, sub_self]
/-- Parabolic cohomology `H^1(ℙ¹_Ω, j_* M) = Z^1_par ⧸ (B^1 ∩ Z^1_par)`. -/
abbrev ParabolicH1 {r : ℕ} (T : Fin r → (V ≃ₗ[K] V)) : Type _ :=
  parabolicCocycles T ⧸ (parabolicCoboundaries T).comap (parabolicCocycles T).subtype
/-- Functorial induced map `ParabolicH1 T₁ →ₗ[K] ParabolicH1 T₂` for equivariant `f : V →ₗ U`. -/
@[expose] def parabolicH1Map {r : ℕ} {T₁ : Fin r → (V ≃ₗ[K] V)} {T₂ : Fin r → (U ≃ₗ[K] U)}
    (f : V →ₗ[K] U) (hf : ∀ i x, f (T₁ i x) = T₂ i (f x)) : ParabolicH1 T₁ →ₗ[K] ParabolicH1 T₂ :=
  let mapZ : parabolicCocycles T₁ →ₗ[K] parabolicCocycles T₂ :=
    ⟨⟨fun a ↦ ⟨fun i ↦ f (a.1 i), ⟨fun i ↦ let ⟨v, hv⟩ := a.2.1 i; ⟨f v, by
          dsimp only; rw [← hv]; change T₂ i (f v) - f v = f (T₁ i v - v); rw [map_sub, hf]⟩,
        by have h := congrArg f a.2.2; rw [map_sum, map_zero] at h
           simpa only [← monodromyPrefix_intertwine T₁ T₂ f hf] using h⟩⟩,
      fun _ _ ↦ Subtype.ext <| funext fun _ ↦ map_add f _ _⟩,
      fun _ _ ↦ Subtype.ext <| funext fun _ ↦ map_smul f _ _⟩
  ((parabolicCoboundaries T₁).comap (parabolicCocycles T₁).subtype).mapQ
    ((parabolicCoboundaries T₂).comap (parabolicCocycles T₂).subtype) mapZ fun a ⟨v, hv⟩ ↦ ⟨f v,
      funext fun i ↦ by
        change T₂ i (f v) - f v = f (a.1 i)
        rw [show a.1 i = T₁ i v - v from (congrFun hv i).symm, map_sub, hf]⟩
/-- Constant-sheaf vanishing: whenever `T_i = 1` for all `i`, `ParabolicH1 T` vanishes. -/
theorem subsingleton_parabolicH1_of_trivial {r : ℕ} (T : Fin r → (V ≃ₗ[K] V))
    (htriv : ∀ i, T i = 1) : Subsingleton (ParabolicH1 T) := ⟨fun x y ↦ by
  have h0 : ∀ z : parabolicCocycles T, z = 0 := fun z ↦ Subtype.ext <| funext fun i ↦ by
    obtain ⟨v, hv⟩ := z.2.1 i; rw [← hv, htriv i]; exact sub_self v
  induction x using Submodule.Quotient.induction_on with | H a =>
  induction y using Submodule.Quotient.induction_on with | H b => rw [h0 a, h0 b]⟩
/-- Dimension count `finrank E + finrank E^⊥ = finrank V` and `E ⊓ E^⊥ = ⊥ ↔ IsCompl E E^⊥`. -/
theorem finrank_orthogonal_and_isCompl_iff_radical_eq_bot [Module.Finite K V] {ω : BilinForm K V}
    (hN : ω.Nondegenerate) (E : Submodule K V) :
    Module.finrank K E + Module.finrank K (ω.orthogonal E) = Module.finrank K V ∧
    (E ⊓ ω.orthogonal E = ⊥ ↔ IsCompl E (ω.orthogonal E)) := by
  let φ : V →ₗ[K] Module.Dual K E :=
    ⟨⟨fun v ↦ ⟨⟨fun e ↦ ω e.1 v, fun _ _ ↦ ω.add_left _ _ _⟩, fun r e ↦ ω.smul_left r e.1 v⟩,
      fun _ _ ↦ LinearMap.ext fun _ ↦ ω.add_right _ _ _⟩,
      fun _ _ ↦ LinearMap.ext fun _ ↦ ω.smul_right _ _ _⟩
  have hker : LinearMap.ker φ = ω.orthogonal E := by
    ext v; simp [φ, BilinForm.mem_orthogonal_iff, LinearMap.ext_iff]
  have hsurj : Function.Surjective φ := fun f ↦ by
    obtain ⟨g, hg⟩ := E.subtype.dualMap_surjective_of_injective E.injective_subtype f
    obtain ⟨v, hv⟩ := (nondeg_bijective hN).2.2 g
    exact ⟨v, LinearMap.ext fun e ↦ by
      change ω e.1 v = f e; rw [← hg]; exact LinearMap.congr_fun hv e.1⟩
  have hdim : Module.finrank K E + Module.finrank K (ω.orthogonal E) = Module.finrank K V := by
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hr
  refine ⟨hdim, ⟨fun hbot ↦ ⟨disjoint_iff.mpr hbot, codisjoint_iff.mpr <|
    Submodule.eq_top_of_finrank_eq ?_⟩, fun hc ↦ disjoint_iff.mp hc.disjoint⟩⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq E (ω.orthogonal E)
  rwa [hbot, finrank_bot, add_zero, hdim] at hsup
/-- Restricted transvection on `E = vanishingSubspace K (Set.range δ)`. -/
@[expose] def vanishingSubspaceTransvection {r : ℕ} (ω : BilinForm K V) (hAlt : ω.IsAlt)
    (δ : Fin r → V) (c : K) (i : Fin r) :
    vanishingSubspace K (Set.range δ) ≃ₗ[K] vanishingSubspace K (Set.range δ) :=
  let TV := (spTransvection ω hAlt (δ i) c : V ≃ₗ[K] V)
  have hst := vanishingMonodromyGroup_le_stabilizing ω hAlt (Set.range δ) c
    (Subgroup.subset_closure ⟨δ i, ⟨i, rfl⟩, rfl⟩)
  LinearEquiv.ofLinearMap
    ⟨⟨fun x ↦ ⟨TV x.1, (hst x.1).mpr x.2⟩, fun _ _ ↦ Subtype.ext (map_add TV _ _)⟩,
      fun _ _ ↦ Subtype.ext (map_smul TV _ _)⟩
    ⟨⟨fun x ↦ ⟨TV.symm x.1, (hst (TV.symm x.1)).mp (by
        change TV (TV.symm x.1) ∈ _; rw [TV.apply_symm_apply]; exact x.2)⟩,
      fun _ _ ↦ Subtype.ext (map_add TV.symm _ _)⟩, fun _ _ ↦ Subtype.ext (map_smul TV.symm _ _)⟩
    (LinearMap.ext fun x ↦ Subtype.ext (TV.apply_symm_apply x.1))
    (LinearMap.ext fun x ↦ Subtype.ext (TV.symm_apply_apply x.1))
/-- Reduced transvection on `E_red = VanishingReduced K ω (Set.range δ)`. -/
@[expose] def reducedVanishingTransvection {r : ℕ} (ω : BilinForm K V) (hAlt : ω.IsAlt)
    (δ : Fin r → V) (c : K) (i : Fin r) :
    VanishingReduced K ω (Set.range δ) ≃ₗ[K] VanishingReduced K ω (Set.range δ) :=
  (spTransvection (svcReducedSymplecticForm ω hAlt (Set.range δ))
    (svcReducedSymplecticForm_isAlt ω hAlt (Set.range δ))
    (vanishingQuotMap ω (Set.range δ) ⟨δ i, Submodule.subset_span ⟨i, rfl⟩⟩) c : _ ≃ₗ[K] _)
/-- Quotient intertwining `vanishingQuotMap ∘ TE i = Tred i ∘ vanishingQuotMap`. -/
theorem quot_intertwine_transvection {r : ℕ} (ω : BilinForm K V) (hAlt : ω.IsAlt)
    (δ : Fin r → V) (c : K) (i : Fin r) (x : vanishingSubspace K (Set.range δ)) :
    vanishingQuotMap ω (Set.range δ) (vanishingSubspaceTransvection ω hAlt δ c i x) =
      reducedVanishingTransvection ω hAlt δ c i (vanishingQuotMap ω (Set.range δ) x) := by
  have h1 : vanishingSubspaceTransvection ω hAlt δ c i x =
      x + c • (ω x.1 (δ i) • ⟨δ i, Submodule.subset_span ⟨i, rfl⟩⟩) :=
    Subtype.ext (spTransvection_apply ω hAlt (δ i) c x.1)
  rw [h1, map_add, map_smul, map_smul]; rfl
/-- Fixity, `H^1`-triviality on `E^⊥, E_rad`, and `H^1(E) ↠ H^1(V)`, `H^1(E) ↪ H^1(E_red)`. -/
theorem parabolicH1_trivial_on_fixed_and_sandwich {r : ℕ} (ω : BilinForm K V) (hAlt : ω.IsAlt)
    (δ : Fin r → V) {c : K} (hc : c ≠ 0)
    (hnotrad : ∀ i, δ i ∉ svcVanishingRadical ω (Set.range δ)) :
    let S := Set.range δ; let E := vanishingSubspace K S
    let TV : Fin r → (V ≃ₗ[K] V) := fun i ↦ (spTransvection ω hAlt (δ i) c : V ≃ₗ[K] V)
    let TE := vanishingSubspaceTransvection ω hAlt δ c
    let Tred := reducedVanishingTransvection ω hAlt δ c
    (∀ (i : Fin r) (x : ω.orthogonal E), TV i x.1 = x.1) ∧
    (∀ (i : Fin r) (x : svcVanishingRadical ω S), TV i x.1 = x.1) ∧
    Subsingleton (ParabolicH1 (fun _ : Fin r ↦ (1 : ω.orthogonal E ≃ₗ[K] ω.orthogonal E))) ∧
    Subsingleton (ParabolicH1 (fun _ : Fin r ↦
      (1 : svcVanishingRadical ω S ≃ₗ[K] svcVanishingRadical ω S))) ∧
    Function.Surjective (parabolicH1Map (T₁ := TE) (T₂ := TV) E.subtype fun _ _ ↦ rfl) ∧
    Function.Injective (parabolicH1Map (T₁ := TE) (T₂ := Tred) (vanishingQuotMap ω S)
      (quot_intertwine_transvection ω hAlt δ c)) := by
  intro S E TV TE Tred
  have hfixO : ∀ (i : Fin r) (x : ω.orthogonal E), TV i x.1 = x.1 := fun i x ↦ by
    rw [show TV i x.1 = x.1 + c • (ω x.1 (δ i) • δ i) from spTransvection_apply ω hAlt (δ i) c x.1,
      hAlt.isRefl _ _ (BilinForm.mem_orthogonal_iff.mp x.2 (δ i) (Submodule.subset_span ⟨i, rfl⟩)),
      zero_smul, smul_zero, add_zero]
  have hrange_E : ∀ i, LinearMap.range ((TE i).toLinearMap - LinearMap.id) =
      K ∙ (⟨δ i, Submodule.subset_span ⟨i, rfl⟩⟩ : E) := fun i ↦ by
    have hne : δ i ∉ ω.orthogonal E := fun ho ↦ hnotrad i ⟨Submodule.subset_span ⟨i, rfl⟩, ho⟩
    rw [BilinForm.mem_orthogonal_iff] at hne; push Not at hne; obtain ⟨u, huE, huδ⟩ := hne
    have h := spTransvection_range_eq_span (ω := ω.comp E.subtype E.subtype)
      (fun x ↦ hAlt x.1) (δ := ⟨δ i, Submodule.subset_span ⟨i, rfl⟩⟩) hc ⟨⟨u, huE⟩, huδ⟩
    exact (congrArg (fun f : E →ₗ[K] E ↦ LinearMap.range (f - LinearMap.id))
      (LinearMap.ext fun x ↦ Subtype.ext (spTransvection_apply ω hAlt (δ i) c x.1))).trans h
  refine ⟨hfixO, fun i x ↦ hfixO i ⟨x.1, x.2.2⟩, subsingleton_parabolicH1_of_trivial _ fun _ ↦ rfl,
    subsingleton_parabolicH1_of_trivial _ fun _ ↦ rfl, fun y ↦ Submodule.Quotient.induction_on _ y
      fun a ↦ by
      have hmem : ∀ i, a.1 i ∈ E := fun i ↦ by
        obtain ⟨v, hv⟩ := a.2.1 i; rw [← hv]; change TV i v - v ∈ E
        rw [spTransvection_apply, add_sub_cancel_left]
        exact E.smul_mem _ (E.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
      refine ⟨Submodule.Quotient.mk ⟨fun i ↦ ⟨a.1 i, hmem i⟩, ⟨fun i ↦ ?_, Subtype.ext ?_⟩⟩, rfl⟩
      · rw [hrange_E i]; obtain ⟨v, hv⟩ := a.2.1 i
        exact Submodule.mem_span_singleton.mpr ⟨c * ω v (δ i), Subtype.ext <| by
          change (c * ω v (δ i)) • δ i = a.1 i; rw [← hv]
          simp [TV, spTransvection_apply, mul_smul]⟩
      · rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        simp_rw [show ∀ (k : Fin (r + 1)) (x : E), (monodromyPrefix TE k x).1 =
          monodromyPrefix TV k x.1 from
          fun k ↦ monodromyPrefix_intertwine TE TV E.subtype (fun _ _ ↦ rfl) k]; exact a.2.2,
    LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun y hy ↦ by
      induction y using Submodule.Quotient.induction_on with | H a =>
        rw [LinearMap.mem_ker] at hy; change Submodule.Quotient.mk _ = 0 at hy
        obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
        induction z using Submodule.Quotient.induction_on with | H e =>
          rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]; refine ⟨e, funext fun i ↦ ?_⟩
          have hkm : (TE i e - e - a.1 i).1 ∈ svcVanishingRadical ω S :=
            ⟨(TE i e - e - a.1 i).2, (Submodule.Quotient.mk_eq_zero
              (vanishingSubmoduleRadical ω S)).mp <| by
              change vanishingQuotMap ω S (TE i e - e - a.1 i) = 0
              rw [map_sub, map_sub, quot_intertwine_transvection,
                show Tred i (vanishingQuotMap ω S e) - vanishingQuotMap ω S e =
                  vanishingQuotMap ω S (a.1 i) from congrFun hz i, sub_self]⟩
          obtain ⟨a₀, ha₀⟩ := Submodule.mem_span_singleton.mp
            ((hrange_E i).symm ▸ Submodule.sub_mem _ (LinearMap.mem_range.mpr ⟨e, rfl⟩) (a.2.1 i))
          have ha₀' : a₀ • (⟨δ i, Submodule.subset_span ⟨i, rfl⟩⟩ : E) = TE i e - e - a.1 i := ha₀
          have ha₀0 : a₀ = 0 := by
            by_contra hne; apply hnotrad i; have := (svcVanishingRadical ω S).smul_mem a₀⁻¹ hkm
            rw [← congrArg Subtype.val ha₀'] at this
            simpa [smul_smul, inv_mul_cancel₀ hne] using this
          change TE i e - e = a.1 i; exact sub_eq_zero.mp (by rw [← ha₀', ha₀0, zero_smul])⟩
private lemma vanishingQuotMap_bijective {ω : BilinForm K V} {S : Set V}
    (hrad : svcVanishingRadical ω S = ⊥) : Function.Bijective (vanishingQuotMap ω S) :=
  ⟨LinearMap.ker_eq_bot.mp (by
    rw [vanishingQuotMap, Submodule.ker_mkQ, eq_bot_iff]
    exact fun x hx ↦ Subtype.ext ((Submodule.mem_bot K).mp (hrad ▸ ⟨x.2, hx⟩))),
    Submodule.mkQ_surjective _⟩
/-- Isolation isomorphism `ParabolicH1(V) ≃ₗ[K] ParabolicH1(E_red)` when `E_rad = ⊥`. -/
@[expose] def gr1VanishingIso [Module.Finite K V] {r : ℕ} (ω : BilinForm K V) (hAlt : ω.IsAlt)
    (hN : ω.Nondegenerate) (δ : Fin r → V) {c : K} (hc : c ≠ 0)
    (hδ0 : ∀ i, δ i ≠ 0) (hrad : svcVanishingRadical ω (Set.range δ) = ⊥) :
    ParabolicH1 (fun i ↦ (spTransvection ω hAlt (δ i) c : V ≃ₗ[K] V)) ≃ₗ[K]
      ParabolicH1 (reducedVanishingTransvection ω hAlt δ c) :=
  let S := Set.range δ; let E := vanishingSubspace K S
  let TV : Fin r → (V ≃ₗ[K] V) := fun i ↦ (spTransvection ω hAlt (δ i) c : V ≃ₗ[K] V)
  let TE := vanishingSubspaceTransvection ω hAlt δ c
  let Tred := reducedVanishingTransvection ω hAlt δ c
  have hs := parabolicH1_trivial_on_fixed_and_sandwich ω hAlt δ hc
    (fun i h ↦ hδ0 i ((Submodule.mem_bot K).mp (hrad ▸ h)))
  have hcomp := (finrank_orthogonal_and_isCompl_iff_radical_eq_bot hN E).2.mp hrad
  have hEV : Function.Bijective (parabolicH1Map (T₁ := TE) (T₂ := TV) E.subtype fun _ _ ↦ rfl) :=
    ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun y hy ↦ by
      induction y using Submodule.Quotient.induction_on with | H a =>
        rw [LinearMap.mem_ker] at hy; change Submodule.Quotient.mk _ = 0 at hy
        obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
        obtain ⟨e, heE, u, huO, hvu⟩ := Submodule.mem_sup.mp
          (hcomp.sup_eq_top ▸ Submodule.mem_top : v ∈ E ⊔ ω.orthogonal E)
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
        refine ⟨⟨e, heE⟩, funext fun i ↦ Subtype.ext ?_⟩; change TV i e - e = (a.1 i).1
        rw [show (a.1 i).1 = TV i v - v from (congrFun hv i).symm, ← hvu, map_add, hs.1 i ⟨u, huO⟩]
        abel), hs.2.2.2.2.1⟩
  let qE : E ≃ₗ[K] VanishingReduced K ω S :=
    LinearEquiv.ofBijective (vanishingQuotMap ω S) (by exact vanishingQuotMap_bijective hrad)
  have hER : Function.Bijective (parabolicH1Map (T₁ := TE) (T₂ := Tred) (vanishingQuotMap ω S)
      (quot_intertwine_transvection ω hAlt δ c)) :=
    ⟨hs.2.2.2.2.2, fun y ↦
      have hinv : ∀ i z, qE.symm (Tred i z) = TE i (qE.symm z) := fun i z ↦ qE.injective <| by
        rw [qE.apply_symm_apply]; change Tred i z = vanishingQuotMap ω S (TE i (qE.symm z))
        conv_lhs => rw [← qE.apply_symm_apply z]
        exact (quot_intertwine_transvection ω hAlt δ c i (qE.symm z)).symm
      ⟨parabolicH1Map (T₁ := Tred) (T₂ := TE) qE.symm.toLinearMap hinv y,
        Submodule.Quotient.induction_on _ y fun a ↦ congrArg Submodule.Quotient.mk
          (Subtype.ext <| funext fun i ↦ qE.apply_symm_apply (a.1 i))⟩⟩
  (LinearEquiv.ofBijective _ hEV).symm.trans (LinearEquiv.ofBijective _ hER)
private lemma comm_transvection_stabilizes {r : ℕ} (ω : BilinForm K V) (hAlt : ω.IsAlt)
    (δ : Fin r → V) {c : K} (hc : c ≠ 0) (hδ0 : ∀ i, δ i ≠ 0)
    (hrad : svcVanishingRadical ω (Set.range δ) = ⊥) (φ : V ≃ₗ[K] V)
    (hφT : ∀ i x, φ ((spTransvection ω hAlt (δ i) c : V ≃ₗ[K] V) x) =
      (spTransvection ω hAlt (δ i) c : V ≃ₗ[K] V) (φ x)) :
    ∀ x : V, φ x ∈ vanishingSubspace K (Set.range δ) ↔ x ∈ vanishingSubspace K (Set.range δ) := by
  let E := vanishingSubspace K (Set.range δ)
  let TV : Fin r → (V ≃ₗ[K] V) := fun i ↦ (spTransvection ω hAlt (δ i) c : V ≃ₗ[K] V)
  have hrg : ∀ i, LinearMap.range ((TV i).toLinearMap - LinearMap.id) = K ∙ δ i := fun i ↦
    spTransvection_range_eq_span hAlt hc <| by
      have hne : δ i ∉ ω.orthogonal E := fun ho ↦ hδ0 i <|
        (Submodule.mem_bot K).mp (hrad ▸ ⟨Submodule.subset_span ⟨i, rfl⟩, ho⟩)
      rw [BilinForm.mem_orthogonal_iff] at hne; push Not at hne
      obtain ⟨u, _, huδ⟩ := hne; exact ⟨u, huδ⟩
  have hmap : ∀ (ψ : V ≃ₗ[K] V), (∀ i x, ψ (TV i x) = TV i (ψ x)) → ∀ x ∈ E, ψ x ∈ E :=
    fun ψ hψT x hx ↦ Submodule.span_induction (p := fun y _ ↦ ψ y ∈ E)
      (mem := fun y hy ↦ by
        obtain ⟨i, rfl⟩ := hy
        obtain ⟨v, hv⟩ : δ i ∈ LinearMap.range ((TV i).toLinearMap - LinearMap.id) :=
          (hrg i).symm ▸ Submodule.mem_span_singleton_self (δ i)
        refine Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i)) (hrg i ▸
          ⟨ψ v, by
            change TV i (ψ v) - ψ v = ψ (δ i); rw [← hψT i v, ← map_sub]; exact congrArg ψ hv⟩))
      (zero := by rw [map_zero]; exact zero_mem E)
      (add := fun _ _ _ _ ha hb ↦ map_add ψ _ _ ▸ E.add_mem ha hb)
      (smul := fun r _ _ ha ↦ map_smul ψ r _ ▸ E.smul_mem r ha) hx
  exact fun x ↦ ⟨fun hx ↦ by
    simpa using hmap φ.symm (fun i u ↦ φ.injective (by
      rw [φ.apply_symm_apply, hφT i (φ.symm u), φ.apply_symm_apply])) (φ x) hx, hmap φ hφT x⟩
section Gr1Descent
variable {r : ℕ} (ω : BilinForm K V) (hAlt : ω.IsAlt) (δ : Fin r → V)
  {c : K} (hc : c ≠ 0) (hδ0 : ∀ i, δ i ≠ 0) (hrad : svcVanishingRadical ω (Set.range δ) = ⊥)
  (φ : V ≃ₗ[K] V) (hφT : ∀ i x, φ ((spTransvection ω hAlt (δ i) c : V ≃ₗ[K] V) x) =
    (spTransvection ω hAlt (δ i) c : V ≃ₗ[K] V) (φ x))
/-- Canonical descent `E_red ≃ₗ[K] E_red` of `φ : V ≃ₗ[K] V` commuting with `T_i` (`E_rad = ⊥`). -/
@[expose] def gr1VanishingDescent :
    VanishingReduced K ω (Set.range δ) ≃ₗ[K] VanishingReduced K ω (Set.range δ) :=
  let S := Set.range δ; let E := vanishingSubspace K S
  have hφE : ∀ x : V, φ x ∈ E ↔ x ∈ E := by
    exact comm_transvection_stabilizes ω hAlt δ hc hδ0 hrad φ hφT
  let φE : E ≃ₗ[K] E := LinearEquiv.ofLinearMap
    ⟨⟨fun x ↦ ⟨φ x.1, (hφE x.1).mpr x.2⟩, fun _ _ ↦ Subtype.ext (map_add φ _ _)⟩,
      fun _ _ ↦ Subtype.ext (map_smul φ _ _)⟩
    ⟨⟨fun x ↦ ⟨φ.symm x.1, (hφE (φ.symm x.1)).mp (by rw [φ.apply_symm_apply]; exact x.2)⟩,
      fun _ _ ↦ Subtype.ext (map_add φ.symm _ _)⟩, fun _ _ ↦ Subtype.ext (map_smul φ.symm _ _)⟩
    (LinearMap.ext fun x ↦ Subtype.ext (φ.apply_symm_apply x.1))
    (LinearMap.ext fun x ↦ Subtype.ext (φ.symm_apply_apply x.1))
  let qE : E ≃ₗ[K] VanishingReduced K ω S :=
    LinearEquiv.ofBijective (vanishingQuotMap ω S) (by exact vanishingQuotMap_bijective hrad)
  (qE.symm.trans φE).trans qE
/-- Explicit quotient formula `φred (q e) = q ⟨φ e, _⟩` for `gr1VanishingDescent`. -/
theorem gr1VanishingDescent_apply (e : vanishingSubspace K (Set.range δ))
    (he : φ e.1 ∈ vanishingSubspace K (Set.range δ)) :
    gr1VanishingDescent ω hAlt δ hc hδ0 hrad φ hφT (vanishingQuotMap ω (Set.range δ) e) =
      vanishingQuotMap ω (Set.range δ) ⟨φ e.1, he⟩ := by
  let qE := LinearEquiv.ofBijective (vanishingQuotMap ω (Set.range δ))
    (vanishingQuotMap_bijective hrad)
  unfold gr1VanishingDescent; dsimp only [LinearEquiv.trans_apply]
  exact congrArg qE (Subtype.ext (congrArg φ (congrArg Subtype.val (qE.symm_apply_apply e))))
/-- `gr1VanishingDescent` intertwines `reducedVanishingTransvection`. -/
theorem gr1VanishingDescent_intertwine :
    ∀ i z, gr1VanishingDescent ω hAlt δ hc hδ0 hrad φ hφT
        (reducedVanishingTransvection ω hAlt δ c i z) =
      reducedVanishingTransvection ω hAlt δ c i
        (gr1VanishingDescent ω hAlt δ hc hδ0 hrad φ hφT z) := fun i z ↦ by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  have hφE := comm_transvection_stabilizes ω hAlt δ hc hδ0 hrad φ hφT
  have hqT := fun u ↦ (quot_intertwine_transvection ω hAlt δ c i u).symm
  change gr1VanishingDescent _ _ _ _ _ _ _ _
    (reducedVanishingTransvection _ _ _ _ i (vanishingQuotMap ω (Set.range δ) x)) =
    reducedVanishingTransvection _ _ _ _ i
      (gr1VanishingDescent _ _ _ _ _ _ _ _ (vanishingQuotMap ω (Set.range δ) x))
  rw [hqT x, gr1VanishingDescent_apply ω hAlt δ hc hδ0 hrad φ hφT _
      ((hφE _).mpr (vanishingSubspaceTransvection ω hAlt δ c i x).2),
    gr1VanishingDescent_apply ω hAlt δ hc hδ0 hrad φ hφT x ((hφE x.1).mpr x.2), hqT]
  exact congrArg (vanishingQuotMap ω (Set.range δ)) (Subtype.ext (hφT i x.1))
/-- Centralizer equivariance of `gr1VanishingIso` under `φ` commuting with `T_i`. -/
theorem gr1VanishingIso_equivariant [Module.Finite K V] (hN : ω.Nondegenerate) :
    let S := Set.range δ; let E := vanishingSubspace K S
    let TV : Fin r → (V ≃ₗ[K] V) := fun i ↦ (spTransvection ω hAlt (δ i) c : V ≃ₗ[K] V)
    let φred := gr1VanishingDescent ω hAlt δ hc hδ0 hrad φ hφT
    (∀ x : V, φ x ∈ E ↔ x ∈ E) ∧
    (∀ (e : E) (he : φ e.1 ∈ E),
      φred (vanishingQuotMap ω S e) = vanishingQuotMap ω S ⟨φ e.1, he⟩) ∧
    ∀ x : ParabolicH1 TV,
      gr1VanishingIso ω hAlt hN δ hc hδ0 hrad (parabolicH1Map φ.toLinearMap hφT x) =
        parabolicH1Map φred.toLinearMap
          (gr1VanishingDescent_intertwine ω hAlt δ hc hδ0 hrad φ hφT)
          (gr1VanishingIso ω hAlt hN δ hc hδ0 hrad x) := by
  intro S E TV φred; have hφE := comm_transvection_stabilizes ω hAlt δ hc hδ0 hrad φ hφT
  refine ⟨hφE, gr1VanishingDescent_apply ω hAlt δ hc hδ0 hrad φ hφT, fun x ↦ ?_⟩
  let TE := vanishingSubspaceTransvection ω hAlt δ c
  let φE : E →ₗ[K] E := ⟨⟨fun u ↦ ⟨φ u.1, (hφE u.1).mpr u.2⟩,
    fun _ _ ↦ Subtype.ext (map_add φ _ _)⟩, fun _ _ ↦ Subtype.ext (map_smul φ _ _)⟩
  let eEV := parabolicH1Map (T₁ := TE) (T₂ := TV) E.subtype fun _ _ ↦ rfl
  let eER := parabolicH1Map (T₁ := TE) (T₂ := reducedVanishingTransvection ω hAlt δ c)
    (vanishingQuotMap ω S) (quot_intertwine_transvection ω hAlt δ c)
  obtain ⟨y, rfl⟩ := (parabolicH1_trivial_on_fixed_and_sandwich ω hAlt δ hc
    (fun i h ↦ hδ0 i ((Submodule.mem_bot K).mp (hrad ▸ h)))).2.2.2.2.1 x
  have h2 : ∀ z : ParabolicH1 TE, gr1VanishingIso ω hAlt hN δ hc hδ0 hrad (eEV z) = eER z :=
    fun z ↦ by unfold gr1VanishingIso; dsimp only [LinearEquiv.trans_apply]
               exact congrArg eER ((LinearEquiv.ofBijective eEV _).symm_apply_apply z)
  rw [show parabolicH1Map φ.toLinearMap hφT (eEV y) =
      eEV (parabolicH1Map φE (fun i u ↦ Subtype.ext (hφT i u.1)) y) from
        Submodule.Quotient.induction_on _ y fun _ ↦ rfl, h2, h2]
  exact Submodule.Quotient.induction_on _ y fun a ↦ congrArg Submodule.Quotient.mk (Subtype.ext <|
    funext fun i ↦ (gr1VanishingDescent_apply ω hAlt δ hc hδ0 hrad φ hφT (a.1 i)
      ((hφE (a.1 i).1).mpr (a.1 i).2)).symm)
end Gr1Descent
/-- Ordered partial cocycle sum `S_k(a) = ∑_{j < k} P_j(a_j)`. -/
@[expose] def parabolicPartialSum {r : ℕ} (T : Fin r → (U ≃ₗ[K] U)) (k : Fin (r + 1)) :
    (Fin r → U) →ₗ[K] U where
  toFun a := ∑ j : Fin r, if j.1 < k.1 then monodromyPrefix T j.castSucc (a j) else 0
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  map_smul' _ _ := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
private lemma parabolicPartialSum_succ {r : ℕ} (T : Fin r → (U ≃ₗ[K] U)) (a : Fin r → U)
    (i : Fin r) : parabolicPartialSum T i.succ a =
      parabolicPartialSum T i.castSucc a + monodromyPrefix T i.castSucc (a i) := by
  simp only [parabolicPartialSum, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_succ, Fin.val_castSucc]
  rw [show monodromyPrefix T i.castSucc (a i) =
    ∑ j : Fin r, if i = j then monodromyPrefix T j.castSucc (a j) else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rcases lt_trichotomy j.1 i.1 with h | h | h
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right (by rintro rfl; omega), add_zero]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (Fin.ext h.symm), zero_add]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by rintro rfl; omega), add_zero]
private lemma cocycle_exists_coords {r : ℕ} (ω : BilinForm K U) (hAlt : ω.IsAlt)
    (hN : ω.Nondegenerate) (δ : Fin r → U) {c : K} (hc : c ≠ 0) (hδ : ∀ i, δ i ≠ 0)
    (a : parabolicCocycles (fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U))) :
    ∃ α : Fin r → K, ∀ i, a.1 i = α i • δ i :=
  Classical.axiomOfChoice fun i ↦ by
    obtain ⟨α, h⟩ := Submodule.mem_span_singleton.mp
      ((ker_and_range_spTransvection_sub_id ω hAlt (δ i) hc).2 hN (hδ i) ▸ a.2.1 i)
    exact ⟨α, h.symm⟩
private lemma parabolicPartialSum_intertwine {r : ℕ} (T₁ : Fin r → (V ≃ₗ[K] V))
    (T₂ : Fin r → (U ≃ₗ[K] U)) (f : V →ₗ[K] U) (hf : ∀ i x, f (T₁ i x) = T₂ i (f x))
    (k : Fin (r + 1)) (a : Fin r → V) :
    parabolicPartialSum T₂ k (fun j ↦ f (a j)) = f (parabolicPartialSum T₁ k a) := by
  simp only [parabolicPartialSum, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    split_ifs; · exact (monodromyPrefix_intertwine T₁ T₂ f hf j.castSucc (a j)).symm
    · exact (map_zero f).symm
private lemma parabolicBilin_symm {r : ℕ} (ω : BilinForm K U) (hAlt : ω.IsAlt) (δ : Fin r → U)
    (c : K) (a b : parabolicCocycles (fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U)))
    (α β : Fin r → K) (ha : ∀ i, a.1 i = α i • δ i) (hb : ∀ i, b.1 i = β i • δ i) :
    let T : Fin r → (U ≃ₗ[K] U) := fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U)
    ∑ i : Fin r, (ω (parabolicPartialSum T i.castSucc b.1) (monodromyPrefix T i.castSucc (a.1 i)) -
        c⁻¹ * β i * α i) =
      ∑ i : Fin r, (ω (parabolicPartialSum T i.castSucc a.1)
        (monodromyPrefix T i.castSucc (b.1 i)) - c⁻¹ * α i * β i) := by
  intro T; apply sub_eq_zero.mp
  have hP := monodromyPrefix_preserve T fun i u v ↦
    symplecticAut_preserve (spTransvection ω hAlt (δ i) c) u v
  let Aa := fun i : Fin r ↦ monodromyPrefix T i.castSucc (a.1 i)
  let Bb := fun i : Fin r ↦ monodromyPrefix T i.castSucc (b.1 i)
  have hdiag : ∀ i, ω (Aa i) (Bb i) = 0 := fun i ↦ by
    rw [show Aa i = monodromyPrefix T i.castSucc (α i • δ i) from congrArg _ (ha i),
      show Bb i = monodromyPrefix T i.castSucc (β i • δ i) from congrArg _ (hb i),
      hP, ω.smul_left, ω.smul_right, hAlt.self_eq_zero]; ring
  have hs1 : ∑ i : Fin r, ω (parabolicPartialSum T i.castSucc b.1) (Aa i) =
      - ∑ i : Fin r, ∑ j : Fin r, if j.1 < i.1 then ω (Aa i) (Bb j) else 0 := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [parabolicPartialSum, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.sum_apply,
      ← Finset.sum_neg_distrib, Fin.val_castSucc]
    exact Finset.sum_congr rfl fun j _ ↦ by
      split_ifs; · exact (hAlt.neg_eq (Aa i) (Bb j)).symm
      · simp
  have hs2 : ∑ i : Fin r, ω (parabolicPartialSum T i.castSucc a.1) (Bb i) =
      ∑ i : Fin r, ∑ j : Fin r, if i.1 < j.1 then ω (Aa i) (Bb j) else 0 :=
    (Finset.sum_congr rfl fun j _ ↦ by
      simp only [parabolicPartialSum, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.sum_apply,
        Fin.val_castSucc]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : i.1 < j.1 <;> simp [h, Aa, Bb]).trans
      Finset.sum_comm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦
      (by ring : c⁻¹ * β i * α i = c⁻¹ * α i * β i), sub_sub_sub_cancel_right, hs1, hs2,
    neg_sub_left, neg_eq_zero, ← Finset.sum_add_distrib, show ∑ i : Fin r, ((∑ j : Fin r,
      if i.1 < j.1 then ω (Aa i) (Bb j) else 0) + ∑ j : Fin r,
      if j.1 < i.1 then ω (Aa i) (Bb j) else 0) = ∑ i : Fin r, ω (Aa i) (∑ j : Fin r, Bb j) from
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, Fin.ext h, hdiag j]
      · rw [ite_eq_right (by omega), ite_eq_left h, zero_add]]
  simp only [show ∑ j, Bb j = 0 from b.2.2, LinearMap.map_zero, Finset.sum_const_zero]
section ParabolicPairing
variable {r : ℕ} (ω : BilinForm K U) (hAlt : ω.IsAlt) (hN : ω.Nondegenerate) (δ : Fin r → U)
  {c : K} (hc : c ≠ 0) (hδ : ∀ i, δ i ≠ 0)
/-- Canonical parabolic Poincaré pairing on `H^1(ℙ¹_Ω, j_* U)` descending `B₀`. -/
@[expose] def parabolicPoincarePairing :
    BilinForm K (ParabolicH1 (fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U))) :=
  let T : Fin r → (U ≃ₗ[K] U) := fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U)
  have hP : ∀ k u v, ω (monodromyPrefix T k u) (monodromyPrefix T k v) = ω u v := by
    exact monodromyPrefix_preserve T fun i u v ↦
      symplecticAut_preserve (spTransvection ω hAlt (δ i) c) u v
  have hv₀ : ∀ i, ∃ v₀ : U, ω v₀ (δ i) ≠ 0 := by exact fun i ↦ exists_bilin_ne_zero_right hN (hδ i)
  let coord : Fin r → (U →ₗ[K] K) := fun i ↦
    (ω (Classical.choose (hv₀ i)) (δ i))⁻¹ • ω (Classical.choose (hv₀ i))
  have hcs : ∀ i (α : K), coord i (α • δ i) = α := fun i α ↦ by
    have hne := Classical.choose_spec (hv₀ i)
    simp only [coord, LinearMap.smul_apply, map_smul, smul_eq_mul]; field_simp [hne]
  have hcsp : ∀ i {x : U}, x ∈ LinearMap.range ((T i).toLinearMap - LinearMap.id) →
      x = coord i x • δ i := fun i {x} hx ↦ by
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp
      ((ker_and_range_spTransvection_sub_id ω hAlt (δ i) hc).2 hN (hδ i) ▸ hx); rw [hcs]
  let B₀ : BilinForm K (parabolicCocycles T) := LinearMap.mk₂ K
    (fun a b ↦ ∑ i : Fin r, (ω (parabolicPartialSum T i.castSucc a.1)
      (monodromyPrefix T i.castSucc (b.1 i)) - c⁻¹ * coord i (a.1 i) * coord i (b.1 i)))
    (fun _ _ _ ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, LinearMap.add_apply,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [SetLike.val_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [SetLike.val_smul, Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hcobL : ∀ a ∈ (parabolicCoboundaries T).comap (parabolicCocycles T).subtype,
      ∀ b : parabolicCocycles T, B₀ a b = 0 := by
    rintro a ⟨u, hu⟩ b; have hui : ∀ i, a.1 i = T i u - u := fun i ↦ (congrFun hu i).symm
    have hps : ∀ k : Fin (r + 1), parabolicPartialSum T k a.1 = monodromyPrefix T k u - u :=
      Fin.induction (by simp [parabolicPartialSum, monodromyPrefix_zero]) fun i ih ↦ by
        rw [parabolicPartialSum_succ, ih, show monodromyPrefix T i.castSucc (a.1 i) =
          monodromyPrefix T i.succ u - monodromyPrefix T i.castSucc u by
            rw [hui i, map_sub, monodromyPrefix_succ]; rfl]; abel
    have hs1 : ∑ i : Fin r, ω (parabolicPartialSum T i.castSucc a.1)
          (monodromyPrefix T i.castSucc (b.1 i)) = ∑ i : Fin r, ω u (b.1 i) := by
      simpa [hps, b.2.2] using show ∑ i : Fin r, ω (monodromyPrefix T i.castSucc u - u)
          (monodromyPrefix T i.castSucc (b.1 i)) = (∑ i : Fin r, ω u (b.1 i)) -
          ω u (∑ i : Fin r, monodromyPrefix T i.castSucc (b.1 i)) by
        simp_rw [ω.sub_left, hP, Finset.sum_sub_distrib, map_sum]
    dsimp only [B₀, LinearMap.mk₂_apply]; rw [Finset.sum_sub_distrib, hs1, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [show a.1 i = (c * ω u (δ i)) • δ i by
        rw [hui i, spTransvection_apply, add_sub_cancel_left, ← mul_smul], hcs]
      conv_lhs => arg 1; rw [hcsp i (b.2.1 i)]
      rw [ω.smul_right]; field_simp [hc]; ring
  let R₀ := (parabolicCoboundaries T).comap (parabolicCocycles T).subtype
  (R₀.liftQ (R₀.liftQ B₀ fun a ha ↦ LinearMap.ext fun b ↦ hcobL a ha b).flip
    fun b hb ↦ LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun a ↦ by
      exact (parabolicBilin_symm ω hAlt δ c a b (fun i ↦ coord i (a.1 i)) (fun i ↦ coord i (b.1 i))
        (fun i ↦ hcsp i (a.2.1 i)) (fun i ↦ hcsp i (b.2.1 i))).symm.trans (hcobL b hb a)).flip
/-- Explicit cocycle evaluation formula for `parabolicPoincarePairing`. -/
theorem parabolicPoincarePairing_apply
    (a b : parabolicCocycles (fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U)))
    (α β : Fin r → K) (ha : ∀ i, a.1 i = α i • δ i) (hb : ∀ i, b.1 i = β i • δ i) :
    let T : Fin r → (U ≃ₗ[K] U) := fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U)
    parabolicPoincarePairing ω hAlt hN δ hc hδ (Submodule.Quotient.mk a)
        (Submodule.Quotient.mk b) =
      ∑ i : Fin r, (ω (parabolicPartialSum T i.castSucc a.1)
        (monodromyPrefix T i.castSucc (b.1 i)) - c⁻¹ * α i * β i) := by
  intro T; have hv₀ : ∀ i, ∃ v₀ : U, ω v₀ (δ i) ≠ 0 := fun i ↦ exists_bilin_ne_zero_right hN (hδ i)
  change ∑ i : Fin r, (ω (parabolicPartialSum T i.castSucc a.1)
    (monodromyPrefix T i.castSucc (b.1 i)) - c⁻¹ * (((ω _ (δ i))⁻¹ • ω _) (a.1 i)) *
      (((ω _ (δ i))⁻¹ • ω _) (b.1 i))) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_; have hne := Classical.choose_spec (hv₀ i)
  rw [ha i, hb i]; simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]; field_simp [hne]
/-- `parabolicPoincarePairing` is symmetric (`Ψ.IsSymm`). -/
theorem parabolicPoincarePairing_isSymm : (parabolicPoincarePairing ω hAlt hN δ hc hδ).IsSymm :=
  ⟨fun x y ↦ Submodule.Quotient.induction_on _ x fun a ↦ Submodule.Quotient.induction_on _ y fun b ↦
    let ⟨α, ha⟩ := cocycle_exists_coords ω hAlt hN δ hc hδ a
    let ⟨β, hb⟩ := cocycle_exists_coords ω hAlt hN δ hc hδ b
    by rw [parabolicPoincarePairing_apply ω hAlt hN δ hc hδ a b α β ha hb,
      parabolicPoincarePairing_apply ω hAlt hN δ hc hδ b a β α hb ha]
       exact (parabolicBilin_symm ω hAlt δ c a b α β ha hb).symm⟩
/-- `parabolicPoincarePairing` is nondegenerate on finite-dimensional `(U, ω)`. -/
theorem parabolicPoincarePairing_nondegenerate [Module.Finite K U] :
    (parabolicPoincarePairing ω hAlt hN δ hc hδ).Nondegenerate := by
  let T : Fin r → (U ≃ₗ[K] U) := fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U)
  have hP := monodromyPrefix_preserve T fun i u v ↦
    symplecticAut_preserve (spTransvection ω hAlt (δ i) c) u v
  have hsep : LinearMap.SeparatingLeft (parabolicPoincarePairing ω hAlt hN δ hc hδ) := fun x hx ↦ by
    induction x using Submodule.Quotient.induction_on with | H a =>
    change Submodule.Quotient.mk a = 0; rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨α, ha⟩ := cocycle_exists_coords ω hAlt hN δ hc hδ a
    let L : (Fin r → K) →ₗ[K] U := ⟨⟨fun β ↦ ∑ i, β i • monodromyPrefix T i.castSucc (δ i),
      fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by simp [Finset.smul_sum, mul_smul]⟩
    let Φ : (Fin r → K) →ₗ[K] K := ⟨⟨fun β ↦ ∑ i, β i * (ω (parabolicPartialSum T i.castSucc a.1)
        (monodromyPrefix T i.castSucc (δ i)) - c⁻¹ * α i),
      fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by simp [Finset.mul_sum, mul_assoc]⟩
    have hker : LinearMap.ker L ≤ LinearMap.ker Φ := fun β hβ ↦ by
      let b : parabolicCocycles T := ⟨fun i ↦ β i • δ i,
        ⟨fun i ↦ (ker_and_range_spTransvection_sub_id ω hAlt (δ i) hc).2 hN (hδ i) ▸
            Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
         by simpa [L, map_smul] using LinearMap.mem_ker.mp hβ⟩⟩
      rw [LinearMap.mem_ker, ← hx (Submodule.Quotient.mk b),
        parabolicPoincarePairing_apply ω hAlt hN δ hc hδ a b α β ha (fun _ ↦ rfl)]
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [b, map_smul, ω.smul_right]; ring
    obtain ⟨ψ, hψ⟩ := (LinearMap.range L).subtype.dualMap_surjective_of_injective
      (LinearMap.range L).injective_subtype
      (((LinearMap.ker L).liftQ Φ hker).comp L.quotKerEquivRange.symm.toLinearMap)
    obtain ⟨v, hv⟩ := (nondeg_bijective hN).1.2 ψ
    have hceq : ∀ i : Fin r, α i = c * ω (parabolicPartialSum T i.castSucc a.1 - v)
        (monodromyPrefix T i.castSucc (δ i)) := fun i ↦ by
      have hi : ω v (L (Pi.single i 1)) = Φ (Pi.single i 1) := by
        simpa only [hv, LinearMap.dualMap_apply, LinearMap.comp_apply, Submodule.subtype_apply,
          LinearEquiv.coe_toLinearMap, show L.quotKerEquivRange.symm ⟨L (Pi.single i 1),
            LinearMap.mem_range_self L _⟩ = Submodule.Quotient.mk (Pi.single i 1) from
            L.quotKerEquivRange.injective (by simp), Submodule.liftQ_apply] using
          LinearMap.congr_fun hψ ⟨L (Pi.single i 1), LinearMap.mem_range_self L _⟩
      rw [show L (Pi.single i 1) = monodromyPrefix T i.castSucc (δ i) by simp [L, Pi.single_apply],
        show Φ (Pi.single i 1) = ω (parabolicPartialSum T i.castSucc a.1)
          (monodromyPrefix T i.castSucc (δ i)) - c⁻¹ * α i by simp [Φ, Pi.single_apply]] at hi
      rw [show ω (parabolicPartialSum T i.castSucc a.1 - v) (monodromyPrefix T i.castSucc (δ i)) =
        c⁻¹ * α i by rw [ω.sub_left]; change _ - ω v _ = _; linear_combination -hi,
        ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    have hind : ∀ k : Fin (r + 1), parabolicPartialSum T k a.1 - v = -(monodromyPrefix T k v) :=
      Fin.induction (by simp [parabolicPartialSum, monodromyPrefix_zero]) fun i ih ↦ by
        rw [parabolicPartialSum_succ, show parabolicPartialSum T i.castSucc a.1 +
          monodromyPrefix T i.castSucc (a.1 i) - v =
          (parabolicPartialSum T i.castSucc a.1 - v) + monodromyPrefix T i.castSucc (a.1 i) by abel,
          ih, show a.1 i = (-(c * ω v (δ i))) • δ i by
            rw [ha i, hceq i, ih, ω.neg_left, hP, mul_neg],
          map_smul, neg_smul, ← neg_add, ← map_smul, ← map_add, monodromyPrefix_succ]
        congr 1; change monodromyPrefix T i.castSucc (v + (c * ω v (δ i)) • δ i) =
          monodromyPrefix T i.castSucc (T i v); rw [spTransvection_apply, ← mul_smul]
    refine ⟨-v, funext fun i ↦ ?_⟩; change T i (-v) - (-v) = a.1 i
    rw [spTransvection_apply, add_sub_cancel_left, ω.neg_left, ← mul_smul, mul_neg, ha i,
      hceq i, hind i.castSucc, ω.neg_left, hP, mul_neg]
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦
    ((parabolicPoincarePairing_isSymm ω hAlt hN δ hc hδ).eq x y).symm.trans (hy x)⟩
private lemma parabolicPoincarePairing_map_core {δ' : Fin r → U} {c' : K} (hc' : c' ≠ 0)
    (hδ' : ∀ i, δ' i ≠ 0) (φ : U ≃ₗ[K] U) {μ : K} (hsim : ∀ u v : U, ω (φ u) (φ v) = μ * ω u v)
    (hφT : ∀ i u, φ ((spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U) u) =
      (spTransvection ω hAlt (δ' i) c' : U ≃ₗ[K] U) (φ u))
    (lam : Fin r → K) (hφδ : ∀ i, φ (δ i) = lam i • δ' i)
    (hscale : ∀ i, c'⁻¹ * lam i * lam i = μ * c⁻¹)
    (x y : ParabolicH1 (fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U))) :
    parabolicPoincarePairing ω hAlt hN δ' hc' hδ' (parabolicH1Map φ.toLinearMap hφT x)
        (parabolicH1Map φ.toLinearMap hφT y) =
      μ * parabolicPoincarePairing ω hAlt hN δ hc hδ x y := by
  let T₁ : Fin r → (U ≃ₗ[K] U) := fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U)
  let T₂ : Fin r → (U ≃ₗ[K] U) := fun i ↦ (spTransvection ω hAlt (δ' i) c' : U ≃ₗ[K] U)
  refine Submodule.Quotient.induction_on _ x fun a ↦ Submodule.Quotient.induction_on _ y fun b ↦ ?_
  obtain ⟨α, ha⟩ := cocycle_exists_coords ω hAlt hN δ hc hδ a
  obtain ⟨β, hb⟩ := cocycle_exists_coords ω hAlt hN δ hc hδ b
  rw [show parabolicH1Map φ.toLinearMap hφT (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨fun i ↦ φ.toLinearMap (a.1 i), _⟩ from rfl,
    show parabolicH1Map φ.toLinearMap hφT (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨fun i ↦ φ.toLinearMap (b.1 i), _⟩ from rfl,
    parabolicPoincarePairing_apply ω hAlt hN δ' hc' hδ' _ _ (fun i ↦ α i * lam i)
      (fun i ↦ β i * lam i) (fun i ↦ by change φ (a.1 i) = _; rw [ha i, map_smul, hφδ i, smul_smul])
      (fun i ↦ by change φ (b.1 i) = _; rw [hb i, map_smul, hφδ i, smul_smul]),
    parabolicPoincarePairing_apply ω hAlt hN δ hc hδ a b α β ha hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only; rw [parabolicPartialSum_intertwine T₁ T₂ φ.toLinearMap hφT,
    (monodromyPrefix_intertwine T₁ T₂ φ.toLinearMap hφT i.castSucc (b.1 i)).symm]
  change ω (φ _) (φ _) - _ = _; rw [hsim, show c'⁻¹ * (α i * lam i) * (β i * lam i) =
    (c'⁻¹ * lam i * lam i) * (α i * β i) by ring, hscale i]; ring
/-- Similitude transport of `parabolicPoincarePairing` under `φ` commuting with `T_i`. -/
theorem parabolicPoincarePairing_map_similitude (φ : U ≃ₗ[K] U) {μ : K}
    (hsim : ∀ u v : U, ω (φ u) (φ v) = μ * ω u v)
    (hφT : ∀ i x, φ ((spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U) x) =
      (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U) (φ x))
    (x y : ParabolicH1 (fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U))) :
    parabolicPoincarePairing ω hAlt hN δ hc hδ (parabolicH1Map φ.toLinearMap hφT x)
        (parabolicH1Map φ.toLinearMap hφT y) =
      μ * parabolicPoincarePairing ω hAlt hN δ hc hδ x y := by
  have hlam : ∀ i : Fin r, ∃ lam : K, φ (δ i) = lam • δ i ∧ lam * lam = μ := fun i ↦ by
    obtain ⟨v₀, hv₀⟩ := exists_bilin_ne_zero_right hN (hδ i)
    let lam : K := (ω v₀ (δ i))⁻¹ * ω (φ v₀) (δ i); have h1 := congrArg (· - φ v₀) (hφT i v₀)
    simp only [← map_sub, spTransvection_apply, add_sub_cancel_left, map_smul, ← mul_smul] at h1
    have hφδ : φ (δ i) = lam • δ i := by
      have h2 := congrArg ((c * ω v₀ (δ i))⁻¹ • ·) h1
      rw [smul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hv₀), one_smul] at h2
      exact h2.trans (by congr 1; dsimp only [lam]; field_simp [hc, hv₀])
    exact ⟨lam, hφδ, mul_right_cancel₀ hv₀ <| by
      rw [mul_assoc, show lam * ω v₀ (δ i) = ω (φ v₀) (δ i) by
        dsimp only [lam]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hv₀, one_mul],
        ← ω.smul_right, ← hφδ, hsim]⟩
  exact parabolicPoincarePairing_map_core ω hAlt hN δ hc hδ hc hδ φ hsim hφT
    (fun i ↦ Classical.choose (hlam i)) (fun i ↦ (Classical.choose_spec (hlam i)).1)
    (fun i ↦ by rw [mul_assoc, (Classical.choose_spec (hlam i)).2, mul_comm]) x y
/-- General similitude conjugation transport of `parabolicPoincarePairing` (`μ ≠ 0`). -/
theorem parabolicPoincarePairing_map_similitude_conj (φ : U ≃ₗ[K] U) {μ : K} (hμ : μ ≠ 0)
    (hsim : ∀ u v : U, ω (φ u) (φ v) = μ * ω u v)
    (x y : ParabolicH1 (fun i ↦ (spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U))) :
    have hφT : ∀ i u, φ ((spTransvection ω hAlt (δ i) c : U ≃ₗ[K] U) u) =
        (spTransvection ω hAlt (φ (δ i)) (μ⁻¹ * c) : U ≃ₗ[K] U) (φ u) := fun i u ↦ by
      simpa [φ.symm_apply_apply] using LinearMap.congr_fun
        (conj_spTransvection_of_similitude ω hAlt φ hμ hsim (δ i) c) (φ u)
    parabolicPoincarePairing ω hAlt hN (fun i ↦ φ (δ i)) (mul_ne_zero (inv_ne_zero hμ) hc)
        (fun i h0 ↦ hδ i (φ.injective (h0.trans (map_zero φ).symm)))
        (parabolicH1Map φ.toLinearMap hφT x) (parabolicH1Map φ.toLinearMap hφT y) =
      μ * parabolicPoincarePairing ω hAlt hN δ hc hδ x y := by
  intro hφT; exact parabolicPoincarePairing_map_core ω hAlt hN δ hc hδ
    (mul_ne_zero (inv_ne_zero hμ) hc) (fun i h0 ↦ hδ i (φ.injective (h0.trans (map_zero φ).symm)))
    φ hsim hφT (fun _ ↦ 1) (fun i ↦ (one_smul K _).symm)
    (fun _ ↦ by rw [mul_one, mul_one, mul_inv, inv_inv, mul_comm]) x y
end ParabolicPairing
private lemma charpoly_dualMap_eq [Module.Finite K V] (F : Module.End K V) :
    F.dualMap.charpoly = F.charpoly := by
  let b := Module.finBasis K V
  rw [← LinearMap.charpoly_toMatrix F b, ← LinearMap.charpoly_toMatrix F.dualMap b.dualBasis,
    LinearMap.dualMap_def, LinearMap.toMatrix_transpose, Matrix.charpoly_transpose]
end ParabolicCohomologyAndSelfDuality
/-! ### Section 4: Closed `0`-Binder Ground Realizations & Drop-One Sharpness -/
section GroundRealizationsAndSharpness
open PaperLib.AlgebraicGeometry.PicardLefschetz NumberTheory.GaloisRepresentations.PicardLefschetz
/-- Standard alternating symplectic form `ω((a,b),(c,d)) = a d - b c` on `Fin 2 → K`. -/
@[expose] def stdSymp2Form (K : Type*) [Field K] : BilinForm K (Fin 2 → K) :=
  LinearMap.mk₂ K (fun x y ↦ x 0 * y 1 - x 1 * y 0) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
/-- `stdSymp2Form K` is alternating and nondegenerate. -/
theorem stdSymp2Form_alt_nondeg (K : Type*) [Field K] :
    (stdSymp2Form K).IsAlt ∧ (stdSymp2Form K).Nondegenerate := by
  have hAlt : (stdSymp2Form K).IsAlt := fun x ↦ by change x 0 * x 1 - x 1 * x 0 = 0; ring
  have hL : LinearMap.SeparatingLeft (stdSymp2Form K) := fun _ hx ↦ funext fun i ↦ by
    fin_cases i <;> [simpa [stdSymp2Form] using hx (Pi.single 1 1);
      simpa [stdSymp2Form] using hx (Pi.single 0 1)]
  exact ⟨hAlt, hL, fun y hy ↦ hL y fun x ↦ hAlt.isRefl _ _ (hy x)⟩
private lemma stdDot2Form_nondeg :
    (Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℚ)).Nondegenerate := by
  have hB : ∀ u v : Fin 2 → ℚ, Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℚ) u v =
      u 0 * v 0 + u 1 * v 1 := fun _ _ ↦ by simp [Matrix.toBilin'_apply, Fin.sum_univ_two]
  have hL : LinearMap.SeparatingLeft (Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℚ)) :=
    fun _ hx ↦ funext fun i ↦ by
      fin_cases i <;> [simpa [hB] using hx (Pi.single 0 1); simpa [hB] using hx (Pi.single 1 1)]
  exact ⟨hL, fun y hy ↦ hL y fun x ↦ by rw [hB, mul_comm (y 0), mul_comm (y 1), ← hB]; exact hy x⟩
private lemma stdSymp2_transv (v : Fin 2 → ℚ) :
    ((spTransvection (stdSymp2Form ℚ) (stdSymp2Form_alt_nondeg ℚ).1 (Pi.single 0 1) 1 :
      SymplecticAut _) : _ ≃ₗ[ℚ] _) v = (fun j : Fin 2 ↦ if j = 0 then v 0 - v 1 else v 1) ∧
    ((spTransvection (stdSymp2Form ℚ) (stdSymp2Form_alt_nondeg ℚ).1 (Pi.single 1 1) 1 :
      SymplecticAut _) : _ ≃ₗ[ℚ] _) v = (fun j : Fin 2 ↦ if j = 0 then v 0 else v 0 + v 1) :=
  ⟨by rw [spTransvection_apply]; funext j; fin_cases j <;> simp [stdSymp2Form]; ring,
   by rw [spTransvection_apply]; funext j; fin_cases j <;> simp [stdSymp2Form]; ring⟩
/-- Sharpness (even fiber `n = 2`): reflection `R` has order `2`, `det = -1`, `(R - id)^2 ≠ 0`. -/
theorem sharpness_even_fiber_orthogonal_reflection_order_two :
    let B : BilinForm ℚ (Fin 2 → ℚ) := (2 : ℚ) • Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℚ)
    let δ : Fin 2 → ℚ := Pi.single 0 1
    have hδ : B δ δ ≠ 0 := by simp [B, δ, Matrix.toBilin'_apply, Fin.sum_univ_two]
    let R := orthogonalPLReflection B δ hδ
    R ^ 2 = 1 ∧ IsOfFinOrder R ∧ orderOf R = 2 ∧
    LinearMap.det (R : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) = -1 ∧
    ((R : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) - LinearMap.id) ^ 2 ≠ 0 ∧
    (∀ k : ℕ, k ≠ 0 → picardLefschetzReflection oddSymplecticLatticeWitness
      (show Pi.single (0 : Fin 2) (1 : ℤ) ∈ oddSymplecticLatticeWitness.vanishingCycles from
        Or.inl rfl) ^ k ≠ 1) := by
  intro B δ hδ R
  have hB : B.IsSymm := ⟨fun _ _ ↦ by simp [B, Matrix.toBilin'_apply, Fin.sum_univ_two]; ring⟩
  exact ⟨orthogonalPLReflection_sq B δ hδ,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, orthogonalPLReflection_sq B δ hδ⟩,
    orderOf_orthogonalPLReflection B (by norm_num) δ hδ, det_orthogonalPLReflection B hB δ hδ,
    orthogonalPLReflection_sub_id_sq_ne_zero B (by norm_num) δ hδ,
    oddSymplecticWitness_transvection_infinite_order.1⟩
/-- Sharpness (nonzero radical): isotropic `δ = (e₀, e₀)` breaks `gr1VanishingIso`. -/
theorem sharpness_nonzero_radical_breaks_gr1VanishingIso :
    let δ : Fin 2 → (Fin 2 → ℚ) := fun _ ↦ Pi.single 0 1; let hQ := (stdSymp2Form_alt_nondeg ℚ).1
    let TV : Fin 2 → ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) :=
      fun i ↦ (spTransvection (stdSymp2Form ℚ) hQ (δ i) 1 : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))
    let Tred := reducedVanishingTransvection (stdSymp2Form ℚ) hQ δ 1
    svcVanishingRadical (stdSymp2Form ℚ) (Set.range δ) ≠ ⊥ ∧
    Nontrivial (ParabolicH1 TV) ∧ Subsingleton (ParabolicH1 Tred) ∧
    IsEmpty (ParabolicH1 TV ≃ₗ[ℚ] ParabolicH1 Tred) := by
  intro δ hQ TV Tred; let e₀ : Fin 2 → ℚ := Pi.single 0 1; let e₁ : Fin 2 → ℚ := Pi.single 1 1
  have hle : vanishingSubspace ℚ (Set.range δ) ≤ ℚ ∙ e₀ :=
    Submodule.span_le.mpr (by rintro _ ⟨_, rfl⟩; exact Submodule.mem_span_singleton_self e₀)
  have hrad_top : vanishingSubmoduleRadical (stdSymp2Form ℚ) (Set.range δ) = ⊤ := eq_top_iff.mpr
    fun u _ ↦ BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hle u.2)
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (hle hw)
      change stdSymp2Form ℚ (s • e₀) u.1 = 0
      rw [← hr, (stdSymp2Form ℚ).smul_left, (stdSymp2Form ℚ).smul_right, hQ.self_eq_zero]; ring
  have hrad_ne : svcVanishingRadical (stdSymp2Form ℚ) (Set.range δ) ≠ ⊥ := fun hbot ↦ by
    have h0 : e₀ = 0 := (Submodule.mem_bot ℚ).mp <| hbot ▸ ⟨Submodule.subset_span ⟨0, rfl⟩,
      show (⟨e₀, Submodule.subset_span ⟨0, rfl⟩⟩ : vanishingSubspace ℚ (Set.range δ)) ∈
        vanishingSubmoduleRadical (stdSymp2Form ℚ) (Set.range δ) by rw [hrad_top]; trivial⟩
    have h00 := congrFun h0 (0 : Fin 2); simp [e₀] at h00
  let a : Fin 2 → (Fin 2 → ℚ) := fun i ↦ if i = 0 then e₀ else -e₀
  have ha_mem : a ∈ parabolicCocycles TV := ⟨fun i ↦ by
    have he1 : TV 0 e₁ - e₁ = -e₀ := by
      rw [show TV 0 e₁ = _ from (stdSymp2_transv e₁).1]; funext j; fin_cases j <;> simp [e₀, e₁]
    fin_cases i
    · exact ⟨-e₁, by change TV 0 (-e₁) - (-e₁) = e₀; rw [map_neg, sub_neg_eq_add,
        show -(TV 0 e₁) + e₁ = -(TV 0 e₁ - e₁) by abel, he1, neg_neg]⟩
    · exact ⟨e₁, he1⟩, by
    rw [Fin.sum_univ_two, show (0 : Fin 2).castSucc = 0 from rfl, monodromyPrefix_zero,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, monodromyPrefix_succ,
      show (0 : Fin 2).castSucc = 0 from rfl, monodromyPrefix_zero, one_mul]
    change e₀ + TV 0 (-e₀) = 0; rw [show TV 0 (-e₀) = _ from (stdSymp2_transv (-e₀)).1]
    funext j; fin_cases j <;> simp [e₀]⟩
  have hnt : Nontrivial (ParabolicH1 TV) := ⟨⟨Submodule.Quotient.mk ⟨a, ha_mem⟩, 0, fun h0 ↦ by
    rw [Submodule.Quotient.mk_eq_zero] at h0; obtain ⟨v, hv⟩ := h0
    have h3 := congrFun ((by simpa [a, parabolicCoboundaryMap] using congrFun hv 0 :
      TV 0 v - v = e₀).symm.trans (by simpa [a, parabolicCoboundaryMap] using congrFun hv 1 :
      TV 0 v - v = -e₀)) 0; simp only [e₀, Pi.single_eq_same, Pi.neg_apply] at h3; norm_num at h3⟩⟩
  have hsubR : Subsingleton (VanishingReduced ℚ (stdSymp2Form ℚ) (Set.range δ)) :=
    ⟨fun x y ↦ Submodule.Quotient.induction_on _ x fun _ ↦ Submodule.Quotient.induction_on _ y
      fun _ ↦ (Submodule.Quotient.eq _).mpr (by rw [hrad_top]; trivial)⟩
  have hsubH : Subsingleton (ParabolicH1 Tred) :=
    ⟨fun x y ↦ Submodule.Quotient.induction_on _ x fun _ ↦ Submodule.Quotient.induction_on _ y
      fun _ ↦ congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩
  exact ⟨hrad_ne, hnt, hsubH, ⟨fun e ↦
    let ⟨x, y, hxy⟩ := hnt; hxy (e.injective (Subsingleton.elim (e x) (e y)))⟩⟩
end GroundRealizationsAndSharpness
end PaperLib.AlgebraicGeometry.Cohomology.Etale
