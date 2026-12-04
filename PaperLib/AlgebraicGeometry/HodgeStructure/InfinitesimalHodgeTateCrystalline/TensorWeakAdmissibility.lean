/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.InfinitesimalHodgeTateCrystalline.WeakAdmissibilityClosure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Tensor-Product Weak Admissibility Closure for Rank-1 and Complete-Flag Modules

Under standard Lean axioms, this module develops:
1. Rank-one tensor-product invariance of weak admissibility
   (`isWeaklyAdmissible_tensorProduct_rankOne`, `isWeaklyAdmissible_rankOne_tensorProduct`).
2. Complete weakly admissible $(\varphi, N)$-flags (`HasCompleteWeaklyAdmissibleFlag`) and
   inductive tensor-product closure (`isWeaklyAdmissible_tensorProduct_of_completeFlag`).
3. A concrete rank-2 `ℚ_[p]` complete-flag witness
   (`swapPadicModule_hasCompleteWeaklyAdmissibleFlag`,
   `isWeaklyAdmissible_swapPadicModule_tensorProduct`).

## Main declarations

* `PaperLib.FilteredPhiNModule.isWeaklyAdmissible_tensorProduct_rankOne`,
  `PaperLib.FilteredPhiNModule.isWeaklyAdmissible_rankOne_tensorProduct`.
* `PaperLib.FilteredPhiNModule.HasCompleteWeaklyAdmissibleFlag`,
  `PaperLib.FilteredPhiNModule.isWeaklyAdmissible_tensorProduct_of_completeFlag`.
* `PaperLib.FilteredPhiNModule.swapPadicModule_hasCompleteWeaklyAdmissibleFlag`,
  `PaperLib.FilteredPhiNModule.isWeaklyAdmissible_swapPadicModule_tensorProduct`.

## References

* J.-M. Fontaine, *Représentations $\ell$-adiques potentiellement semi-stables*,
  Astérisque 223 (1994), 321–347.
* P. Colmez and J.-M. Fontaine, *Construction des représentations $p$-adiques semi-stables*,
  Invent. Math. 140 (2000), 1–43.

## Formalization notes

* All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped TensorProduct

namespace PaperLib.FilteredPhiNModule

open PaperLib.PadicHodge (isExhaustiveSeparatedDecreasing_shift)
open Submodule hiding map_top sum_mem mk_eq_zero
open Submodule renaming hodgeEndpoint_stepZFiltration → hEsZ,
  tmul_mem_cauchyTensorZFiltration → ctTm, cauchyTensorZFiltration_le_iff → ctLe, mem_comap → mCp,
  hodgeEndpoint_pullback_linearEquiv → hEpb, stepZFiltration_apply → sZFa,
  map_comap_eq_of_surjective → mcEs, hodgeEndpoint → sHE

open LinearMap (baseChange_id rTensor_tmul lTensor_surjective mem_ker ker_eq_bot)
open LinearMap renaming baseChange_comp → bCcp, comp_apply → cAp,
  congr_fun → lCf, restrictScalars_injective → rSi

open LinearEquiv renaming coe_toLinearMap → cLM, newtonEndpoint_def → leNd
open TensorProduct (tmul_add smul_tmul inductionOn lid)
open Module (finrank finrank_baseChange finBasis)
open Module.Basis renaming semilinearToMatrix_apply → sTMa, newtonEndpoint_def → mbNd
open Finset (mem_univ)
open Finset renaming sum_add_distrib → sAd
open Function (Exact)
open _root_.FilteredPhiNModule
open _root_.FilteredPhiNModule renaming tensorProduct_filtration → tpFl,
  isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero → wAac,
  isWeaklyAdmissible_swapPadicModule → wAsw, swapPadicModule_filtration → swFl,
  ffDeg_of_finrank_eq_zero → ffDz, ffDeg_def → ffDd, subobject_filtration → sFl

private abbrev IsESD {L V : Type*} [DivisionRing L] [AddCommGroup V] [Module L V]
    (F : ℤ → Submodule L V) := Submodule.IsExhaustiveSeparatedDecreasing F

private abbrev FMod := _root_.FilteredPhiNModule

private abbrev AVZ (K₀ : Type*) [DivisionRing K₀] := AddValuation K₀ (WithTop ℤ)

private abbrev SInv {K₀ : Type*} [DivisionRing K₀] (σ : K₀ ≃+* K₀) (v : AVZ K₀) :=
    v.IsSigmaInvariant σ.toRingHom

private noncomputable abbrev cTF := @cauchyTensorZFiltration

private lemma pba {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W]
    [Module K W] (f : V →ₗ[K] W) (F : ℤ → Submodule K W) (i : ℤ) :
    pullbackZFiltration f F i = (F i).comap f := rfl

private lemma bcl {K₀ K A B : Type*} [Field K₀] [Field K] [Algebra K₀ K] [AddCommGroup A] [Module
    K₀ A] [AddCommGroup B] [Module K₀ B] (e : A ≃ₗ[K₀] B) : (e.baseChange K₀ K A B).toLinearMap =
    e.toLinearMap.baseChange K := rfl

private lemma cBc {K₀ K A B C : Type*} [Field K₀] [Field K] [Algebra K₀ K] [AddCommGroup A]
    [Module K₀ A] [AddCommGroup B] [Module K₀ B] [AddCommGroup C] [Module K₀ C] (f : A →ₗ[K₀] B)
    (g : B →ₗ[K₀] C) (h : A →ₗ[K₀] C) (hfg : g ∘ₗ f = h) (S : Submodule K (K ⊗[K₀] C)) :
    (S.comap (g.baseChange K)).comap (f.baseChange K) = S.comap (h.baseChange K) := by
  rw [← comap_comp, ← bCcp, hfg]

private lemma iBc {K₀ K E₁ E₂ : Type*} [Field K₀] [Field K] [Algebra K₀ K] [AddCommGroup E₁]
    [Module K₀ E₁] [AddCommGroup E₂] [Module K₀ E₂] {f : E₁ →ₗ[K₀] E₂} (hf : Function.Injective f) :
    Function.Injective (f.baseChange K) :=
  let ⟨r, hr⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
  Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun
    (by rw [← bCcp, hr, baseChange_id] : (r.baseChange K) ∘ₗ (f.baseChange K) = _) z

private noncomputable abbrev nEq := @newtonEndpoint_eq_of_equiv

section ModCtx

variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K]

variable {D : Type*} [AddCommGroup D] [Module K₀ D]

private lemma fESD (M : FMod p K₀ σ K D) : IsESD M.filtration :=
    M.filtration_exhaustiveSeparatedDecreasing

private lemma hEd (M : FMod p K₀ σ K D) : M.hodgeEndpoint = sHE M.filtration :=
  _root_.FilteredPhiNModule.hodgeEndpoint_def M

private lemma nEd [FiniteDimensional K₀ D] (M : FMod p K₀ σ K D) (v : AVZ K₀) : M.newtonEndpoint v
    = M.frobenius.newtonEndpoint v := _root_.FilteredPhiNModule.newtonEndpoint_def M v

private def sSL (c : K₀ˣ) (φ : D ≃ₛₗ[σ.toRingHom] D) : D ≃ₛₗ[σ.toRingHom] D :=
  { toFun x := (c : K₀) • φ x, invFun y := φ.symm (((c⁻¹ : K₀ˣ) : K₀) • y),
    left_inv x := by dsimp only; rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul, φ.symm_apply_apply],
    right_inv y := by dsimp only; rw [φ.apply_symm_apply, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul],
    map_add' _ _ := by rw [φ.map_add, smul_add], map_smul' _ _ := by rw [φ.map_smulₛₗ, smul_comm] }

private def rTw (M : FMod p K₀ σ K D) (c : K₀ˣ) (k : ℤ) : FMod p K₀ σ K D :=
  { frobenius := sSL c M.frobenius, monodromy := M.monodromy, filtration i := M.filtration (i + k),
    monodromy_nilpotent := M.monodromy_nilpotent,
    monodromy_frobenius x := by
      change M.monodromy ((c : K₀) • M.frobenius x) = (p : K₀) • ((c : K₀) • M.frobenius _)
      rw [map_smul, M.monodromy_frobenius, smul_comm],
    filtration_exhaustiveSeparatedDecreasing :=
      isExhaustiveSeparatedDecreasing_shift M.filtration_exhaustiveSeparatedDecreasing k }

private lemma nSL [FiniteDimensional K₀ D] (φ : D ≃ₛₗ[σ.toRingHom] D) (c : K₀ˣ) {v : AVZ K₀} :
    (sSL c φ).newtonEndpoint v = φ.newtonEndpoint v + v.intVal (c : K₀) * (finrank K₀ D : ℤ) := by
  let b := finBasis K₀ D; have hm : b.semilinearToMatrix (sSL c φ).toLinearMap =
      (c : K₀) • b.semilinearToMatrix φ.toLinearMap := by
    ext i j; change b.repr ((c : K₀) • φ (b j)) i = _; simp [smul_eq_mul]; rfl
  rw [leNd, mbNd, hm, Matrix.det_smul, Fintype.card_fin, v.intVal_mul_of_ne_zero (pow_ne_zero _
    c.ne_zero) (b.det_semilinearToMatrix_ne_zero φ), v.intVal_pow_of_ne_zero c.ne_zero, leNd,
    mbNd]; ring

private lemma rtD [FiniteDimensional K₀ D] (N : FMod p K₀ σ K D) (c : K₀ˣ) (k : ℤ) {v : AVZ K₀}
    (hvc : v.intVal (c : K₀) = -k) :
    (rTw N c k).hodgeEndpoint - (rTw N c k).newtonEndpoint v = N.hodgeEndpoint -
      N.newtonEndpoint v := by
  rw [hEd, nEd, show (rTw N c k).filtration = fun i ↦ N.filtration (i + k) from rfl, show (rTw N c
    k).frobenius = sSL c N.frobenius from rfl, hodgeEndpoint_shift (fESD N) k, nSL, hvc, ← hEd,
    ← nEd]
  ring

private lemma rtWA [FiniteDimensional K₀ D] (M : FMod p K₀ σ K D) (c : K₀ˣ) (k : ℤ) {v : AVZ K₀}
    (hvc : v.intVal (c : K₀) = -k) : (rTw M c k).IsWeaklyAdmissible v ↔ M.IsWeaklyAdmissible v := by
  have hstab (D' : Submodule K₀ D) : (rTw M c k).IsPhiNStable D' ↔ M.IsPhiNStable D' :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ (inv_smul_smul₀ c.ne_zero (M.frobenius x)) ▸
      D'.smul_mem (c : K₀)⁻¹ (h1 x hx), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ D'.smul_mem _ (h1 x hx),
      h2⟩⟩
  have hsub (D' h1) := (show (rTw M c k).subobject D' ((hstab D').mpr h1) =
    rTw (M.subobject D' h1) c k by ext <;> rfl) ▸ rtD (M.subobject D' h1) c k hvc
  have := rtD M c k hvc; rw [isWeaklyAdmissible_iff, isWeaklyAdmissible_iff]
  exact ⟨fun ⟨_, hle⟩ ↦ ⟨by omega, fun D' h1 ↦ by
    have := hle D' ((hstab D').mpr h1); have := hsub D' h1; omega⟩, fun ⟨_, hle⟩ ↦ ⟨by omega,
    fun D' h2 ↦ by have h1 := (hstab D').mp h2; have := hle D' h1; have := hsub D' h1; omega⟩⟩

private noncomputable abbrev dBC := TensorProduct.AlgebraTensorModule.distribBaseChange

section PrivateTensorHelpers

variable {A B C : Type*} [AddCommGroup A] [Module K₀ A] [AddCommGroup B] [Module K₀ B]
  [AddCommGroup C] [Module K₀ C]

private noncomputable abbrev rC {E B' : Type*} [AddCommGroup E] [Module K E] [AddCommGroup B']
    [Module K B'] (f : B' →ₗ[K] K) : E ⊗[K] B' →ₗ[K] E := (TensorProduct.rid K E).toLinearMap.comp
    (LinearMap.lTensor E f)

private lemma dRT (f : A →ₗ[K₀] B) : (dBC K₀ K B C).toLinearMap ∘ₗ (f.rTensor C).baseChange K =
    ((f.baseChange K).rTensor (K ⊗[K₀] C)) ∘ₗ (dBC K₀ K A C).toLinearMap :=
  rSi K₀ <| TensorProduct.ext' fun _ w ↦ w.inductionOn (fun _ _ ↦ by simp)
    fun _ _ u v ↦ by simp only [tmul_add, map_add, u, v]

private lemma ts1 (a : K) (x : A) (y : B) : (a ⊗ₜ[K₀] y) ⊗ₜ[K] ((1 : K) ⊗ₜ[K₀] x) = ((1 : K)
    ⊗ₜ[K₀] y) ⊗ₜ[K] (a ⊗ₜ[K₀] x) := by
  rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', smul_tmul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

section KVecs

variable {X Y Z : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup
  Z] [Module K Z]

private lemma cCmL (FX : ℤ → Submodule K X) (FY : ℤ → Submodule K Y) (m : ℤ) : cTF FX FY m ≤ (cTF
    FY FX m).comap (TensorProduct.comm K X Y).toLinearMap :=
  ctLe.mpr fun i x hx y hy ↦ by
    rw [mCp]; change y ⊗ₜ[K] x ∈ _; rw [show i = m - (m - i) by omega] at hx; exact ctTm hy hx

private lemma cMem (bB : Module.Basis (Fin (finrank K Y)) K Y)
    (wB : Fin (finrank K Y) → ℤ) {FB : ℤ → Submodule K Y} (hbB : IsAdaptedZBasis FB bB wB)
    {FE : ℤ → Submodule K X} (hFE : IsESD FE) (m : ℤ) (z : X ⊗[K] Y) :
    z ∈ cTF FE FB m ↔ ∀ s, rC (bB.coord s) z ∈ FE (m - wB s) := by
  have hc (s) (x : X) (y : Y) : rC (bB.coord s) (x ⊗ₜ[K] y) = (bB.repr y s) • x := by simp
  refine ⟨fun hz s ↦ (ctLe.mpr fun i x hx y hy ↦ by
    rw [mCp, hc]; by_cases hlt : wB s < m - i
    · rw [((isAdaptedZBasis_iff_repr bB wB).mp hbB (m -
      i) y).mp hy s hlt, zero_smul]; exact zero_mem _
    · exact (FE (m - wB s)).smul_mem _ (hFE.antitone (by omega) hx) :
      cTF FE FB m ≤ (FE (m - wB s)).comap _) hz, fun hcoords ↦ ?_⟩
  rw [show z = ∑ s, (rC (bB.coord s) z) ⊗ₜ[K] bB s from z.inductionOn
    (fun x y ↦ by simp_rw [hc, smul_tmul, ← TensorProduct.tmul_sum, bB.sum_repr])
    (fun _ _ a b ↦ by (conv_lhs => rw [a, b]); simp [TensorProduct.add_tmul, sAd])]
  refine Submodule.sum_mem _ fun s _ ↦ ctTm (hcoords s) ?_
  rw [sub_sub_cancel, hbB (wB s)]; exact subset_span ⟨s, (le_rfl : wB s ≤ wB s), rfl⟩

private lemma cStL [FiniteDimensional K Z] {ι : X →ₗ[K] Y} {F₁ : ℤ → Submodule K X} {F : ℤ →
    Submodule K Y} {FB : ℤ → Submodule K Z} (hF₁ : IsESD F₁) (hF : IsESD F) (hFB : IsESD FB)
    (hcomap : ∀ i, (F i).comap ι = F₁ i) (m : ℤ) : (cTF F FB m).comap (ι.rTensor Z) = cTF F₁ FB m
    := by
  obtain ⟨bB, wB, hbB⟩ := hFB.exists_isAdaptedZBasis
  have hcι (s) (z : X ⊗[K] Z) : rC (bB.coord s) (ι.rTensor Z z) = ι (rC (bB.coord s) z) :=
    z.inductionOn (fun _ _ ↦ by simp) fun _ _ a b ↦ by simp only [map_add, a, b]
  ext z; rw [mCp, cMem bB wB hbB hF m _, cMem bB wB hbB hF₁ m z]
  exact forall_congr' fun s ↦ by rw [hcι, ← hcomap (m - wB s), mCp]

end KVecs

section FinitePrivate

variable [FiniteDimensional K₀ A] [FiniteDimensional K₀ B] [FiniteDimensional K₀ C]

private lemma rTF (MA : FMod p K₀ σ K A) (MB : FMod p K₀ σ K B) (MC : FMod p K₀ σ K C)
    (f : A →ₗ[K₀] B) (hφ : ∀ x, MB.frobenius (f x) = f (MA.frobenius x)) (z : A ⊗[K₀] C) :
    (MB.tensorProduct MC).frobenius (f.rTensor C z) =
    f.rTensor C ((MA.tensorProduct MC).frobenius z) :=
  z.inductionOn (fun _ _ ↦ by
    simp only [tensorProduct_frobenius, rTensor_tmul, LinearEquiv.semilinearTensorCongr_tmul, hφ])
    fun _ _ a b ↦ by simp only [map_add, a, b]

private lemma rTM (MA : FMod p K₀ σ K A) (MB : FMod p K₀ σ K B) (MC : FMod p K₀ σ K C)
    (f : A →ₗ[K₀] B) (hN : ∀ x, MB.monodromy (f x) = f (MA.monodromy x)) :
    (MB.tensorProduct MC).monodromy ∘ₗ f.rTensor C =
    f.rTensor C ∘ₗ (MA.tensorProduct MC).monodromy := TensorProduct.ext' fun x y ↦ by
  change MB.monodromy (f x) ⊗ₜ[K₀] y + f x ⊗ₜ[K₀] MC.monodromy y =
    f.rTensor C (MA.monodromy x ⊗ₜ[K₀] y + x ⊗ₜ[K₀] MC.monodromy y); simp [hN]

private lemma tpEqL (MA : FMod p K₀ σ K A) (MB : FMod p K₀ σ K B) (MC : FMod p K₀ σ K C) {v : AVZ
    K₀} (hv : SInv σ v) (e : A ≃ₗ[K₀] B) (hφ : ∀ x, MB.frobenius (e x) = e (MA.frobenius x)) (hN :
    ∀ x, MB.monodromy (e x) = e (MA.monodromy x)) (hfil : pullbackZFiltration (e.baseChange K₀ K A
    B).toLinearMap MB.filtration = MA.filtration) (hWA : (MA.tensorProduct MC).IsWeaklyAdmissible
    v) : (MB.tensorProduct MC).IsWeaklyAdmissible v := by
  refine isWeaklyAdmissible_of_equiv hv (e.rTensor C) (rTF MA MB MC _ hφ) (LinearMap.congr_fun
    (rTM MA MB MC _ hN)) (funext fun m ↦ ?_) hWA
  have hc := cStL (ι := e.toLinearMap.baseChange K) (fESD MA) (fESD MB) (fESD MC)
    (fun i ↦ by rw [← hfil, pba, bcl e]) m
  rw [pba, show ((e.rTensor C).baseChange K₀ K _ _).toLinearMap = (e.toLinearMap.rTensor
    C).baseChange K from rfl, tpFl, pba, ← comap_comp, dRT, comap_comp, hc]; rfl

end FinitePrivate

end PrivateTensorHelpers

section RankOneDecls

variable [FiniteDimensional K₀ D]

/-- Tensoring `rankOne` on the left with a weakly admissible module is weakly admissible. -/
theorem isWeaklyAdmissible_tensorProduct_rankOne (c : K₀ˣ) (r : ℤ) (M : FilteredPhiNModule p K₀ σ
    K D) {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) (hv_c : v.intVal
    (c : K₀) = r) (hWA : M.IsWeaklyAdmissible v) : ((rankOne p K₀ σ K c r).tensorProduct
    M).IsWeaklyAdmissible v := by
  let eL := (lid K₀ D).symm; let eK := LinearEquiv.baseChange K₀ K _ _ eL
  refine isWeaklyAdmissible_of_equiv hv eL (fun x ↦ by
    change (rankOneFrobenius σ c) 1 ⊗ₜ[K₀] M.frobenius x =
      (1 : K₀) ⊗ₜ[K₀] ((c : K₀) • M.frobenius x)
    rw [rankOneFrobenius_apply, σ.map_one, mul_one, ← smul_tmul, smul_eq_mul, mul_one])
    (fun x ↦ by change (0 : K₀ →ₗ[K₀] K₀) 1 ⊗ₜ[K₀] x + 1 ⊗ₜ[K₀] M.monodromy x =
      (1 : K₀) ⊗ₜ[K₀] M.monodromy x; simp) (funext fun m ↦ ?_) ((rtWA M c (-r) (by simpa)).mpr hWA)
  let eqv := TensorProduct.AlgebraTensorModule.rid K₀ K K
  have heq (w : K ⊗[K₀] D) : (dBC K₀ K K₀ D) (eK w) = (eqv.symm 1) ⊗ₜ[K] w :=
    w.inductionOn (fun a x ↦ ts1 a x 1) fun _ _ a b ↦ by simp [tmul_add, a, b]
  ext z; rw [pba, tpFl, pba, mCp, mCp, cLM]; change (dBC K₀ K K₀ D) (eK z) ∈ cTF (stepZFiltration
    K (K ⊗[K₀] K₀) r) M.filtration m ↔ z ∈ M.filtration (m - r); rw [heq]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ctTm (by simp [sZFa]) hz⟩
  simpa using (ctLe.mpr fun i x hx y hy ↦ by
    rw [sZFa] at hx; split_ifs at hx
    · exact (M.filtration _).smul_mem _ ((fESD M).antitone (by omega) hy)
    · rw [mem_bot] at hx; subst hx; simp : cTF (stepZFiltration K (K ⊗[K₀] K₀) r) M.filtration m ≤
    (M.filtration (m -
      r)).comap ((lid K (K ⊗[K₀] D)).toLinearMap.comp (LinearMap.rTensor _ eqv.toLinearMap))) hz

/-- Tensoring `rankOne` on the right with a weakly admissible module is weakly admissible. -/
theorem isWeaklyAdmissible_rankOne_tensorProduct (M : FilteredPhiNModule p K₀ σ K D) (c : K₀ˣ) (r
    : ℤ) {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) (hv_c : v.intVal
    (c : K₀) = r) (hWA : M.IsWeaklyAdmissible v) : (M.tensorProduct (rankOne p K₀ σ K c
    r)).IsWeaklyAdmissible v := by
  let e := TensorProduct.comm K₀ K₀ D; let R := rankOne p K₀ σ K c r
  have hmap : (dBC K₀ K D K₀).toLinearMap ∘ₗ (e.baseChange K₀ K _ _).toLinearMap =
      (TensorProduct.comm K (K ⊗[K₀] K₀) (K ⊗[K₀] D)).toLinearMap ∘ₗ (dBC K₀ K K₀ D).toLinearMap :=
    rSi K₀ <| TensorProduct.ext' fun a w ↦ w.inductionOn (fun x y ↦ ts1 a x y) fun _ _ u v ↦ by
      simp only [tmul_add, map_add, u, v]
  refine isWeaklyAdmissible_of_equiv hv (M₁ := R.tensorProduct M) (M₂ := M.tensorProduct R) e
    (fun z ↦ z.inductionOn (fun _ _ ↦ rfl) fun _ _ a b ↦ by simp only [map_add, a, b])
    (fun z ↦ z.inductionOn (fun a x ↦ by change _ + _ = e (_ + _); rw [map_add, add_comm]; rfl)
      fun _ _ a b ↦ by simp only [map_add, a, b])
    (funext fun m ↦ by
      ext z; have hz := lCf hmap z; simp only [cAp, pba, tpFl, mCp, cLM] at hz ⊢
      rw [hz]; exact ⟨fun h ↦ (by have h' := cCmL M.filtration R.filtration m h; rwa [mCp, cLM,
        ← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply] at h'), fun h ↦ cCmL R.filtration
        M.filtration m h⟩) (isWeaklyAdmissible_tensorProduct_rankOne c r M hv hv_c hWA)

/-- Complete weakly admissible `(φ, N)`-flag. -/
def HasCompleteWeaklyAdmissibleFlag (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀
    (WithTop ℤ)) : Prop := ∃ (U : Fin (finrank K₀ D + 1) → Submodule K₀ D) (hU : ∀ j,
    M.IsPhiNStable (U j)), U 0 = ⊥ ∧ U (Fin.last (finrank K₀ D)) = ⊤ ∧ Monotone U ∧ (∀ j,
    (M.subobject (U j) (hU j)).IsWeaklyAdmissible v) ∧ (∀ j : Fin (finrank K₀ D), finrank K₀ (U
    j.succ) = finrank K₀ (U j.castSucc) + 1)

/-- Unfolded definition of `HasCompleteWeaklyAdmissibleFlag`. -/
theorem hasCompleteWeaklyAdmissibleFlag_def (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation
    K₀ (WithTop ℤ)) : HasCompleteWeaklyAdmissibleFlag M v = (∃ (U : Fin (finrank K₀ D + 1) →
    Submodule K₀ D) (hU : ∀ j, M.IsPhiNStable (U j)), U 0 = ⊥ ∧ U (Fin.last (finrank K₀ D)) = ⊤ ∧
    Monotone U ∧ (∀ j, (M.subobject (U j) (hU j)).IsWeaklyAdmissible v) ∧ (∀ j : Fin (finrank K₀
    D), finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1)) := by
  rw [HasCompleteWeaklyAdmissibleFlag]

/-- Characterization of `HasCompleteWeaklyAdmissibleFlag`. -/
@[grind =]
theorem hasCompleteWeaklyAdmissibleFlag_iff {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} :
    HasCompleteWeaklyAdmissibleFlag M v ↔ (∃ (U : Fin (finrank K₀ D + 1) → Submodule K₀ D)
      (hU : ∀ j, M.IsPhiNStable (U j)), U 0 = ⊥ ∧ U (Fin.last (finrank K₀ D)) = ⊤ ∧ Monotone U ∧
      (∀ j, (M.subobject (U j) (hU j)).IsWeaklyAdmissible v) ∧
      (∀ j : Fin (finrank K₀ D), finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1)) := Iff.rfl

end RankOneDecls

section FlagSec

variable {D₁ D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁] [AddCommGroup
  D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂] (M₁ : FilteredPhiNModule p K₀ σ K D₁) (M₂ :
  FilteredPhiNModule p K₀ σ K D₂) {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant
  σ.toRingHom)

include hv

private lemma r1TP {E : Type*} [AddCommGroup E] [Module K₀ E] [FiniteDimensional K₀ E] (Q : FMod p
    K₀ σ K E) (hdim : finrank K₀ E = 1) (hWA : Q.IsWeaklyAdmissible v) (hM₂ :
    M₂.IsWeaklyAdmissible v) : (Q.tensorProduct M₂).IsWeaklyAdmissible v := by
  let b := Module.finBasisOfFinrankEq K₀ E hdim; let c₀ := b.repr (Q.frobenius (b 0)) 0
  have hb0 : Q.frobenius (b 0) = c₀ • b 0 := by
    simpa [Fin.sum_univ_one, c₀] using (b.sum_repr (Q.frobenius (b 0))).symm
  let c := Units.mk0 c₀ fun h ↦ b.ne_zero 0 (Q.frobenius.injective (by rw [hb0, h, zero_smul,
    map_zero])); let e := (b.equivFun.trans (LinearEquiv.funUnique (Fin 1) K₀ K₀)).symm
  let R := rankOne p K₀ σ K c Q.hodgeEndpoint
  have hes (x : K₀) : e x = x • b 0 :=
    e.symm.injective (by rw [e.symm_apply_apply]; simp [e])
  have hφ (x) : Q.frobenius (e x) = e (R.frobenius x) := by
    rw [hes, Q.frobenius.map_smulₛₗ, hb0, smul_smul, hes]
    change (σ.toRingHom x * c₀) • b 0 = (rankOneFrobenius σ c x) • b 0
    rw [rankOneFrobenius_apply, mul_comm]; rfl
  have hfil : pullbackZFiltration (e.baseChange K₀ K K₀ E).toLinearMap Q.filtration =
    R.filtration := by
    obtain ⟨b', w', hw'⟩ := (fESD Q).exists_isAdaptedZBasis
    have hw0 (s) : w' s = Q.hodgeEndpoint := by
      have : finrank K (K ⊗[K₀] E) = 1 := by rw [finrank_baseChange, hdim]
      rw [hEd, hw'.hodgeEndpoint_eq_sum]; exact (Finset.sum_eq_single s (fun _ _ h ↦ absurd
        (Fin.ext (by omega)) h) fun h ↦ absurd (mem_univ _) h).symm
    funext i; rw [pba, hw' i]; change comap _ _ = stepZFiltration K (K ⊗[K₀] K₀) Q.hodgeEndpoint i
    rw [sZFa]; split_ifs with hi
    · rw [show {s | i ≤ w' s} =
      Set.univ from Set.eq_univ_of_forall fun s ↦ by simpa [hw0 s] using hi,
        Set.image_univ, b'.span_eq, comap_top]
    · rw [show {s | i ≤ w' s} = ∅ from Set.eq_empty_of_forall_notMem fun s h ↦ hi (hw0 s ▸ h),
        Set.image_empty, span_empty, comap_bot, ker_eq_bot.mpr (e.baseChange K₀ K K₀ E).injective]
  have hv_c : v.intVal (c : K₀) = Q.hodgeEndpoint := by
    rw [← newtonEndpoint_rankOne p σ K c _ hv, nEd, ← nEq hv e R.frobenius Q.frobenius hφ, ← nEd,
      hWA.1]
  exact tpEqL R Q M₂ hv e hφ (fun y ↦ by
    rw [Q.isCrystalline_of_finrank_le_one hdim.le, LinearMap.zero_apply]
    change 0 = e ((0 : K₀ →ₗ[K₀] K₀) y); simp) hfil
    (isWeaklyAdmissible_tensorProduct_rankOne c Q.hodgeEndpoint M₂ hv hv_c hM₂)

private lemma fStep (hM₂ : M₂.IsWeaklyAdmissible v) {U₀ U₁ : Submodule K₀ D₁} (hU₀ :
    M₁.IsPhiNStable U₀) (hU₁ : M₁.IsPhiNStable U₁) (hleU : U₀ ≤ U₁) (hWA₀ : (M₁.subobject U₀
    hU₀).IsWeaklyAdmissible v) (hWA₁ : (M₁.subobject U₁ hU₁).IsWeaklyAdmissible v) (hdim : finrank
    K₀ U₁ = finrank K₀ U₀ + 1) (ih : ((M₁.subobject U₀ hU₀).tensorProduct M₂).IsWeaklyAdmissible
    v) : ((M₁.subobject U₁ hU₁).tensorProduct M₂).IsWeaklyAdmissible v := by
  let S₀ := M₁.subobject U₀ hU₀; let S₁ := M₁.subobject U₁ hU₁; let U₀' := U₀.comap U₁.subtype
  have hU₀' : S₁.IsPhiNStable U₀' := ⟨fun x hx ↦ hU₀.1 x.1 hx, fun x hx ↦ hU₀.2 x.1 hx⟩
  let Q := S₁.quotient U₀' hU₀'; let ι₀ := inclusion hleU; let π₀ := U₀'.mkQ
  have hex₀ : Exact ι₀ π₀ := fun x ↦ by
    simp [ι₀, π₀, Quotient.mk_eq_zero, U₀', Set.mem_range, Subtype.ext_iff]
  have hιK₁ := cStL (K := K) (Z := K ⊗[K₀] D₂) (fESD S₀) (fESD S₁) (fESD M₂)
    fun i ↦ cBc ι₀ U₁.subtype U₀.subtype (by ext; rfl) (M₁.filtration i)
  have hιK₂ (i : ℤ) : (cTF S₁.filtration M₂.filtration i).map (π₀.baseChange K |>.rTensor _) =
      cTF Q.filtration M₂.filtration i := by
    have hq (m) : (S₁.filtration m).map (π₀.baseChange K) = Q.filtration m :=
      (congrFun (S₁.quotient_filtration U₀' hU₀') m).symm
    exact le_antisymm (Submodule.map_le_iff_le_comap.mpr <| ctLe.mpr fun j x hx y hy ↦ by
      rw [mCp, rTensor_tmul]; exact ctTm (hq j ▸ mem_map_of_mem hx) hy) (ctLe.mpr fun j x₂ hx₂
      y hy ↦ by rw [← hq j] at hx₂; obtain ⟨x, hx, rfl⟩ := hx₂; exact ⟨x ⊗ₜ[K] y, ctTm hx hy, rfl⟩)
  have hQM₂ : (Q.tensorProduct M₂).IsWeaklyAdmissible v := by
    let e₀ := (comapSubtypeEquivOfLe hleU).symm; let S₀' := S₁.subobject U₀' hU₀'
    have hS₀ : S₀'.IsWeaklyAdmissible v :=
      isWeaklyAdmissible_of_equiv hv e₀ (fun _ ↦ rfl) (fun _ ↦ rfl)
      (funext fun i ↦ by
        rw [pba, sFl, pba, sFl, pba, ← comap_comp, bcl e₀, ← bCcp, ← comap_comp, ← bCcp]; rfl) hWA₀
    have hsum := S₁.ffDeg_subobject_add_quotient hv U₀' hU₀'
    rw [((wAac S₀' v).mp hS₀).2, ((wAac S₁ v).mp hWA₁).2, zero_add] at hsum
    have := finrank_quotient_add_finrank U₀'; have hfe : finrank K₀ U₀ = finrank K₀ U₀' :=
      e₀.finrank_eq
    exact r1TP M₂ hv Q (by omega) ((wAac Q v).mpr ⟨hWA₁.isAcyclic.of_strict_surjective hv
      U₀'.mkQ_surjective (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), hsum⟩) hM₂
  exact isWeaklyAdmissible_of_strict_exact hv
    (Module.Flat.rTensor_preserves_injective_linearMap ι₀ (inclusion_injective hleU))
    (LinearMap.rTensor_surjective D₂ U₀'.mkQ_surjective) (rTensor_exact D₂ hex₀ U₀'.mkQ_surjective)
    (rTF S₀ S₁ M₂ ι₀ fun _ ↦ rfl) (fun z ↦ (rTF S₁ Q M₂ π₀ (fun _ ↦ rfl) z).symm)
    (lCf (rTM S₀ S₁ M₂ ι₀ fun _ ↦ rfl)) (fun z ↦ (lCf (rTM S₁ Q M₂ π₀ fun _ ↦ rfl) z).symm)
    (fun i ↦ by rw [tpFl, pba, ← comap_comp, dRT, comap_comp, hιK₁ i]; rfl)
    (fun i ↦ let e1 := dBC K₀ K U₁ D₂; let e2 := dBC K₀ K (U₁ ⧸ U₀') D₂
      map_injective_of_injective e2.injective <| by
        rw [tpFl, tpFl, pba, pba, ← map_comp, dRT π₀, map_comp, show (e1.toLinearMap : _ →ₗ[K] _) =
          e1 from rfl, mcEs e1.surjective, mcEs e2.surjective]; exact hιK₂ i) ih hQM₂

/-- **Complete-flag tensor closure**. -/
theorem isWeaklyAdmissible_tensorProduct_of_completeFlag
    (hflag : HasCompleteWeaklyAdmissibleFlag M₁ v) (hM₂ : M₂.IsWeaklyAdmissible v) :
    (M₁.tensorProduct M₂).IsWeaklyAdmissible v := by
  obtain ⟨U, hUs, h0, htop, hUm, hUw, hUd⟩ := hflag
  have hstep : ∀ k (hk : k ≤ finrank K₀ D₁), ((M₁.subobject (U ⟨k, Nat.lt_succ_of_le hk⟩)
      (hUs _)).tensorProduct M₂).IsWeaklyAdmissible v := Nat.rec (fun hk ↦ by
    have hfd : finrank K₀ (↥(U ⟨0, Nat.lt_succ_of_le hk⟩) ⊗[K₀] D₂) = 0 := by
      rw [Module.finrank_tensorProduct, show U ⟨0, Nat.lt_succ_of_le hk⟩ =
        ⊥ from h0, finrank_bot, zero_mul]
    have : Subsingleton (↥(U ⟨0, Nat.lt_succ_of_le hk⟩) ⊗[K₀] D₂) := Module.finrank_zero_iff.mp hfd
    exact (wAac _ v).mpr ⟨fun _ _ ↦ by rw [ffDz _ v Module.finrank_zero_of_subsingleton,
      ffDz _ v hfd],
      ffDz _ v hfd⟩) fun k ih hk ↦
    let j : Fin (finrank K₀ D₁) := ⟨k, hk⟩; fStep M₁ M₂ hv hM₂ (hUs j.castSucc) (hUs j.succ)
      (hUm j.castSucc_le_succ) (hUw j.castSucc) (hUw j.succ) (hUd j) (ih (Nat.le_of_succ_le hk))
  exact tpEqL (M₁.subobject (U (Fin.last (finrank K₀ D₁))) (hUs _)) M₁ M₂ hv
    ((LinearEquiv.ofEq _ _ htop).trans topEquiv) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (funext fun i ↦ by ext w; simp; rfl) (hstep (finrank K₀ D₁) le_rfl)

end FlagSec

end ModCtx

section SwapFlagWitness

open Padic (addValuation)

variable (p : ℕ) [hp : Fact p.Prime]

/-- Concrete non-degenerate witness for `HasCompleteWeaklyAdmissibleFlag`: the rank-2
coordinate-swap module `swapPadicModule p` admits the complete $(\varphi, N)$-stable weakly
admissible flag `0 ⊂ span{![1, 1]} ⊂ ℚ_[p]^2`. -/
theorem swapPadicModule_hasCompleteWeaklyAdmissibleFlag :
    HasCompleteWeaklyAdmissibleFlag (swapPadicModule p) (addValuation (p := p)) := by
  let U : Fin (finrank ℚ_[p] (Fin 2 → ℚ_[p]) + 1) → Submodule ℚ_[p] (Fin 2 → ℚ_[p]) :=
    fun j ↦ if j.val = 0 then ⊥ else if j.val = 1 then
      Submodule.span ℚ_[p] {![(1 : ℚ_[p]), 1]} else ⊤
  have hfix : (swapPadicModule p).frobenius (![(1 : ℚ_[p]), 1]) = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  have hU : ∀ j, (swapPadicModule p).IsPhiNStable (U j) := by
    intro j
    by_cases h0 : j.val = 0
    · simp only [U, h0, ↓reduceIte]; exact (swapPadicModule p).isPhiNStable_bot
    · by_cases h1 : j.val = 1
      · simp only [U, h1, ↓reduceIte]
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          rw [map_smul, hfix]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        · rw [swapPadicModule_monodromy, LinearMap.zero_apply]; exact Submodule.zero_mem _
      · simp only [U, h0, h1, ↓reduceIte]; exact (swapPadicModule p).isPhiNStable_top
  have hne : (![(1 : ℚ_[p]), 1] : Fin 2 → ℚ_[p]) ≠ 0 := fun h ↦
    one_ne_zero (congrFun h 0)
  have hdim : finrank ℚ_[p] (Fin 2 → ℚ_[p]) = 2 := by simp
  have hd0 : finrank ℚ_[p] (⊥ : Submodule ℚ_[p] (Fin 2 → ℚ_[p])) = 0 := finrank_bot _ _
  have hd1 : finrank ℚ_[p] (Submodule.span ℚ_[p] {![(1 : ℚ_[p]), 1]}) = 1 :=
    finrank_span_singleton hne
  have hd2 : finrank ℚ_[p] (⊤ : Submodule ℚ_[p] (Fin 2 → ℚ_[p])) = 2 := by
    rw [finrank_top, hdim]
  have hwa : ∀ j, ((swapPadicModule p).subobject (U j) (hU j)).IsWeaklyAdmissible addValuation := by
    intro j
    refine isWeaklyAdmissible_subobject_of_ffDeg_eq_zero
      (AddValuation.isSigmaInvariant_id _) (wAsw p) (hU j) ?_
    have hjlt : j.val < 3 := by have := j.isLt; omega
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj
    · have hU0 : U j = ⊥ := by simp only [U, hj, ↓reduceIte]
      have hfd0 : finrank ℚ_[p] ↥(U j) = 0 := by rw [hU0, hd0]
      exact ffDeg_of_finrank_eq_zero _ _ hfd0
    · have hU1 : U j = Submodule.span ℚ_[p] {![(1 : ℚ_[p]), 1]} := by
        simp only [U, hj, Nat.one_ne_zero, ↓reduceIte]
      have hfd1 : finrank ℚ_[p] ↥(U j) = 1 := by rw [hU1, hd1]
      let bD := Module.finBasisOfFinrankEq ℚ_[p] ↥(U j) hfd1
      let v₀ : Fin 2 → ℚ_[p] := (bD 0).1
      have hv0 : v₀ ∈ Submodule.span ℚ_[p] {![(1 : ℚ_[p]), 1]} := by
        rw [← hU1]; exact (bD 0).2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv0
      have hfrob_b0 : ((swapPadicModule p).subobject (U j) (hU j)).frobenius (bD 0) = bD 0 :=
        Subtype.ext <| by
          change (swapPadicModule p).frobenius v₀ = v₀
          rw [← hc, map_smul, hfix]
      have hN : ((swapPadicModule p).subobject (U j) (hU j)).newtonEndpoint addValuation = 0 := by
        rw [nEd, LinearEquiv.newtonEndpoint_eq_basis (AddValuation.isSigmaInvariant_id _) bD,
          Module.Basis.newtonEndpoint_def, Matrix.det_unique, Module.Basis.semilinearToMatrix_apply]
        change (addValuation (bD.repr (((swapPadicModule p).subobject (U j) (hU j)).frobenius
          (bD 0)) 0)).untopD 0 = 0
        rw [hfrob_b0, bD.repr_self, Finsupp.single_eq_same, AddValuation.map_one]
        rfl
      have hsub_fil : ((swapPadicModule p).subobject (U j) (hU j)).filtration =
          stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] ↥(U j)) 0 := by
        funext i
        rw [sFl, pba, swFl, sZFa, sZFa]
        split_ifs
        · exact comap_top _
        · rw [comap_bot, ker_eq_bot.mpr (iBc (U j).injective_subtype)]
      have hH : ((swapPadicModule p).subobject (U j) (hU j)).hodgeEndpoint = 0 := by
        rw [hEd, hsub_fil, hEsZ, zero_mul]
      rw [ffDeg_def, hH, hN, sub_self]
    · have h0' : (2 : ℕ) ≠ 0 := by decide
      have h1' : (2 : ℕ) ≠ 1 := by decide
      have hU2 : U j = ⊤ := by simp only [U, hj, h0', h1', ↓reduceIte]
      have hsub_eq : ((swapPadicModule p).subobject (U j) (hU j)).ffDeg addValuation =
          ((swapPadicModule p).subobject ⊤ (swapPadicModule p).isPhiNStable_top).ffDeg
            addValuation := by
        rw [ffDeg_def, ffDeg_def]
        let e : ↥(U j) ≃ₗ[ℚ_[p]] ↥(⊤ : Submodule ℚ_[p] (Fin 2 → ℚ_[p])) :=
          LinearEquiv.ofEq _ _ hU2
        have hN_eq : ((swapPadicModule p).subobject ⊤
              (swapPadicModule p).isPhiNStable_top).newtonEndpoint addValuation =
            ((swapPadicModule p).subobject (U j) (hU j)).newtonEndpoint addValuation := by
          rw [nEd, nEd]
          exact nEq (AddValuation.isSigmaInvariant_id _) e _ _ fun _ ↦ rfl
        have hH_eq : ((swapPadicModule p).subobject ⊤
              (swapPadicModule p).isPhiNStable_top).hodgeEndpoint =
            ((swapPadicModule p).subobject (U j) (hU j)).hodgeEndpoint := by
          rw [hEd, hEd, ← hEpb (e.baseChange ℚ_[p] ℚ_[p] _ _) _]
          congr 1; funext i; rw [pba, sFl, pba, sFl, pba, ← comap_comp, bcl e, ← bCcp]; rfl
        rw [hH_eq, hN_eq]
      rw [hsub_eq, ffDeg_subobject_top _ (AddValuation.isSigmaInvariant_id _),
        ffDeg_def, (wAsw p).1, sub_self]
  refine ⟨U, hU, rfl, ?_, fun i j hij ↦ ?_, hwa, fun j ↦ ?_⟩
  · simp [U, hdim]
  · have hilt : i.val < 3 := by have := i.isLt; omega
    have hjlt : j.val < 3 := by have := j.isLt; omega
    have hijv : i.val ≤ j.val := hij
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi | hi | hi <;>
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj <;>
      simp only [U, hi, hj, ↓reduceIte] <;>
      first | exact bot_le | exact le_rfl | exact le_top | omega
  · have hjlt : j.val < 2 := by have := j.isLt; omega
    rcases (by omega : j.val = 0 ∨ j.val = 1) with hj | hj
    · have h0c : j.castSucc.val = 0 := hj
      have hU0 : U j.castSucc = ⊥ := by simp only [U, h0c, ↓reduceIte]
      have hU1 : U j.succ = Submodule.span ℚ_[p] {![(1 : ℚ_[p]), 1]} := by
        simp only [U, show j.succ.val = 1 by simp [hj], Nat.one_ne_zero, ↓reduceIte]
      rw [hU0, hU1, hd0, hd1]
    · have h1c : j.castSucc.val = 1 := hj
      have hU1 : U j.castSucc = Submodule.span ℚ_[p] {![(1 : ℚ_[p]), 1]} := by
        simp only [U, h1c, Nat.one_ne_zero, ↓reduceIte]
      have hU2 : U j.succ = ⊤ := by
        simp only [U, show j.succ.val = 2 by simp [hj], show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rw [hU1, hU2, hd1, hd2]

/-- Tensor-product witness instantiating `isWeaklyAdmissible_tensorProduct_of_completeFlag` on
`swapPadicModule p`. -/
theorem isWeaklyAdmissible_swapPadicModule_tensorProduct :
    ((swapPadicModule p).tensorProduct (swapPadicModule p)).IsWeaklyAdmissible
      (addValuation (p := p)) :=
  isWeaklyAdmissible_tensorProduct_of_completeFlag (swapPadicModule p) (swapPadicModule p)
    (AddValuation.isSigmaInvariant_id _) (swapPadicModule_hasCompleteWeaklyAdmissibleFlag p)
    (wAsw p)

end SwapFlagWitness

end PaperLib.FilteredPhiNModule
