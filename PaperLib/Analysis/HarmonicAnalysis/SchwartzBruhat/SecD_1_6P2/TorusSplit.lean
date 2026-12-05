/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.ElemSchwartz
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Torus-Factor Completed Projective Tensor Splitting for Elementary Schwartz–Bruhat Spaces

This module proves the completed projective tensor product splitting isomorphism with a torus
factor for elementary abelian Schwartz–Bruhat spaces
(`ElemAbelianSchwartz.completedTensorTorusCLE`):
`CompletedProjectiveTensor ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b)) ≃L[ℂ]`
`ElemAbelianSchwartz m (n + b) r F`.

## Main declarations

- `ElemAbelianSchwartz.splitTorusEquiv`, `ElemAbelianSchwartz.splitModelEquiv`: canonical
  topological group splittings for torus factors.
- `ElemAbelianSchwartz.tensorMul`, `ElemAbelianSchwartz.tensorTorusToElem`: continuous bilinear
  product map and induced continuous linear map on the completed projective tensor product.
- `ElemAbelianSchwartz.torusFourierSliceCLM`, `ElemAbelianSchwartz.elemToTensorTorus`: Fourier
  slice operators along the torus factor and the inverse completed-tensor expansion.
- `ElemAbelianSchwartz.completedTensorTorusCLE`: the Fréchet completed projective tensor product
  isomorphism with a torus factor, together with the concrete witness
  `ElemAbelianSchwartz.completedTensorTorusCLE_gaussianWitness_mFourier_zero`.

## Source correspondence

- F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes p-adiques*, Bull. Soc. Math. France 89 (1961), 43–75;
  M. S. Osborne, *On the Schwartz–Bruhat space and the Paley–Wiener theorem for locally compact
  abelian groups*, J. Funct. Anal. 19 (1975), 40–49.
-/

public section

open Filter LocallyConvex MeasureTheory Set Topology
open scoped BigOperators ContDiff NNReal Uniformity

namespace SchwartzBruhat

namespace ElemAbelianSchwartz

variable {m n r : ℕ} {F : Type*} [Fintype F]

private abbrev JetSpace (m n j : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin m → ℝ) × (Fin n → ℝ)) ℂ

private lemma one_add_pow_le_two_pow_mul {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 + a) ^ k ≤ (2 : ℝ) ^ k * (1 + a ^ k) :=
  (add_pow_le zero_le_one ha k).trans <|
    by rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le k 1]

/-! ### Torus splitting and completed projective tensor product isomorphism -/

section TorusSplitting

/-- Canonical topological group isomorphism
`UnitAddTorus (Fin n) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin (n + b))`. -/
def splitTorusEquiv (n b : ℕ) :
    UnitAddTorus (Fin n) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin (n + b)) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun θ := (fun i ↦ θ (Fin.castAdd b i), fun j ↦ θ (Fin.natAdd n j))
  left_inv p := by ext i <;> simp
  right_inv θ := by
    ext k; rcases h : finSumFinEquiv.symm k with i | j
    · have hk : k = Fin.castAdd b i := by
        simpa [finSumFinEquiv_apply_left] using
          (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv h)
      simp [hk]
    · have hk : k = Fin.natAdd n j := by
        simpa [finSumFinEquiv_apply_right] using
          (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv h)
      simp [hk]
  map_add' p q := by
    ext k; change Sum.elim (p.1 + q.1) (p.2 + q.2) (finSumFinEquiv.symm k) =
      Sum.elim p.1 p.2 (finSumFinEquiv.symm k) + Sum.elim q.1 q.2 (finSumFinEquiv.symm k)
    rcases finSumFinEquiv.symm k with i | j <;> rfl
  continuous_toFun := continuous_pi fun k ↦ by
    rcases finSumFinEquiv.symm k with i | j
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply (Fin.castAdd b i)).prodMk
      (continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j))

@[simp, grind =] theorem splitTorusEquiv_apply_castAdd (n b : ℕ) (θ₁ : UnitAddTorus (Fin n))
    (θ₂ : UnitAddTorus (Fin b)) (i : Fin n) :
    splitTorusEquiv n b (θ₁, θ₂) (Fin.castAdd b i) = θ₁ i := by simp [splitTorusEquiv]

@[simp, grind =] theorem splitTorusEquiv_apply_natAdd (n b : ℕ) (θ₁ : UnitAddTorus (Fin n))
    (θ₂ : UnitAddTorus (Fin b)) (j : Fin b) :
    splitTorusEquiv n b (θ₁, θ₂) (Fin.natAdd n j) = θ₂ j := by simp [splitTorusEquiv]

@[simp, grind =] theorem splitTorusEquiv_symm_fst (n b : ℕ) (θ : UnitAddTorus (Fin (n + b)))
    (i : Fin n) : ((splitTorusEquiv n b).symm θ).1 i = θ (Fin.castAdd b i) := (rfl)

@[simp, grind =] theorem splitTorusEquiv_symm_snd (n b : ℕ) (θ : UnitAddTorus (Fin (n + b)))
    (j : Fin b) : ((splitTorusEquiv n b).symm θ).2 j = θ (Fin.natAdd n j) := (rfl)

/-- Canonical topological group isomorphism
`ElemAbelianModel m n r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m (n + b) r F`. -/
def splitModelEquiv (m n b r : ℕ) (F : Type*) [Add F] [TopologicalSpace F] :
    ElemAbelianModel m n r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m (n + b) r F where
  toFun q := (q.1.1, splitTorusEquiv n b (q.1.2.1, q.2), q.1.2.2.1, q.1.2.2.2)
  invFun p := ((p.1, ((splitTorusEquiv n b).symm p.2.1).1, p.2.2.1, p.2.2.2),
    ((splitTorusEquiv n b).symm p.2.1).2)
  left_inv q := by rcases q with ⟨⟨x, θ₁, ν, a⟩, θ₂⟩; simp
  right_inv p := by rcases p with ⟨x, θ, ν, a⟩; simp
  map_add' q₁ q₂ := by
    rcases q₁ with ⟨⟨x₁, θ₁, ν₁, a₁⟩, φ₁⟩; rcases q₂ with ⟨⟨x₂, θ₂, ν₂, a₂⟩, φ₂⟩
    simp only [Prod.mk_add_mk]; congr 1; congr 1
    exact map_add (splitTorusEquiv n b) (θ₁, φ₁) (θ₂, φ₂)
  continuous_toFun :=
    (continuous_fst.comp continuous_fst).prodMk <|
      ((splitTorusEquiv n b).continuous.comp
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_snd)).prodMk <|
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  continuous_invFun := by
    have hinv : Continuous (fun p : ElemAbelianModel m (n + b) r F ↦
        (splitTorusEquiv n b).symm p.2.1) :=
      (splitTorusEquiv n b).symm.continuous.comp (continuous_fst.comp continuous_snd)
    exact (continuous_fst.prodMk ((continuous_fst.comp hinv).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))).prodMk
      (continuous_snd.comp hinv)

@[simp, grind =] theorem splitModelEquiv_apply (m n b r : ℕ) {F : Type*} [Add F]
    [TopologicalSpace F] (x : Fin m → ℝ) (θ₁ : UnitAddTorus (Fin n)) (ν : Fin r → ℤ) (a : F)
    (θ₂ : UnitAddTorus (Fin b)) :
    splitModelEquiv m n b r F ((x, θ₁, ν, a), θ₂) =
      (x, splitTorusEquiv n b (θ₁, θ₂), ν, a) := (rfl)

@[simp, grind =] theorem splitModelEquiv_symm_apply (m n b r : ℕ) {F : Type*} [Add F]
    [TopologicalSpace F] (x : Fin m → ℝ) (θ : UnitAddTorus (Fin (n + b))) (ν : Fin r → ℤ) (a : F) :
    (splitModelEquiv m n b r F).symm (x, θ, ν, a) =
      ((x, ((splitTorusEquiv n b).symm θ).1, ν, a), ((splitTorusEquiv n b).symm θ).2) := (rfl)

private def splitRealTorusLIE (m n b : ℕ) :
    (((Fin m → ℝ) × (Fin n → ℝ)) × (Fin b → ℝ)) ≃ₗᵢ[ℝ] ((Fin m → ℝ) × (Fin (n + b) → ℝ)) where
  toFun p := (p.1.1, fun k ↦ Sum.elim p.1.2 p.2 (finSumFinEquiv.symm k))
  invFun q := ((q.1, fun i ↦ q.2 (Fin.castAdd b i)), fun j ↦ q.2 (Fin.natAdd n j))
  left_inv p := by rcases p with ⟨⟨x, θ₁⟩, θ₂⟩; ext k <;> simp
  right_inv q := by
    rcases q with ⟨x, θ⟩; refine Prod.ext rfl (funext fun k ↦ ?_)
    rcases h : finSumFinEquiv.symm k with i | j
    · have hk : k = Fin.castAdd b i := by
        simpa [finSumFinEquiv_apply_left] using
          (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv h)
      simp [hk]
    · have hk : k = Fin.natAdd n j := by
        simpa [finSumFinEquiv_apply_right] using
          (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv h)
      simp [hk]
  map_add' p q := Prod.ext rfl (funext fun k ↦ by
    change Sum.elim (p.1.2 + q.1.2) (p.2 + q.2) (finSumFinEquiv.symm k) =
      Sum.elim p.1.2 p.2 (finSumFinEquiv.symm k) + Sum.elim q.1.2 q.2 (finSumFinEquiv.symm k)
    rcases finSumFinEquiv.symm k with i | j <;> rfl)
  map_smul' c p := Prod.ext rfl (funext fun k ↦ by
    change Sum.elim (c • p.1.2) (c • p.2) (finSumFinEquiv.symm k) =
      c • Sum.elim p.1.2 p.2 (finSumFinEquiv.symm k)
    rcases finSumFinEquiv.symm k with i | j <;> rfl)
  norm_map' p := by
    rcases p with ⟨⟨x, θ₁⟩, θ₂⟩
    have hmerge : ‖(fun k : Fin (n + b) ↦ Sum.elim θ₁ θ₂ (finSumFinEquiv.symm k))‖ =
        max ‖θ₁‖ ‖θ₂‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg θ₁) (le_max_left _ _))).2 fun k ↦ by
        rcases finSumFinEquiv.symm k with i | j
        · exact (norm_le_pi_norm θ₁ i).trans (le_max_left _ _)
        · exact (norm_le_pi_norm θ₂ j).trans (le_max_right _ _))
      (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
          simpa using norm_le_pi_norm (fun k ↦ Sum.elim θ₁ θ₂ (finSumFinEquiv.symm k))
            (Fin.castAdd b i))
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ by
          simpa using norm_le_pi_norm (fun k ↦ Sum.elim θ₁ θ₂ (finSumFinEquiv.symm k))
            (Fin.natAdd n j)))
    change max ‖x‖ ‖fun k : Fin (n + b) ↦ Sum.elim θ₁ θ₂ (finSumFinEquiv.symm k)‖ =
      max (max ‖x‖ ‖θ₁‖) ‖θ₂‖
    rw [hmerge, max_assoc]

private lemma coe_splitRealTorusLIE {b : ℕ} (x : Fin m → ℝ) (θ₁ : Fin n → ℝ) (θ₂ : Fin b → ℝ) :
    (fun k : Fin (n + b) ↦ ((splitRealTorusLIE m n b ((x, θ₁), θ₂)).2 k : UnitAddCircle)) =
      splitTorusEquiv n b (fun i ↦ (θ₁ i : UnitAddCircle), fun j ↦ (θ₂ j : UnitAddCircle)) := by
  ext k
  change ((Sum.elim θ₁ θ₂ (finSumFinEquiv.symm k) : ℝ) : UnitAddCircle) =
    Sum.elim (fun i ↦ (θ₁ i : UnitAddCircle)) (fun j ↦ (θ₂ j : UnitAddCircle))
      (finSumFinEquiv.symm k)
  rcases finSumFinEquiv.symm k with i | j <;> rfl

private lemma norm_iteratedFDeriv_iteratedFDeriv {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G) (q j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ q (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (q + j) f x‖ := by
  induction q generalizing j with
  | zero => rw [norm_iteratedFDeriv_zero, zero_add]
  | succ q ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih (j + 1), Nat.succ_add, Nat.add_succ]

private lemma norm_iteratedFDeriv_comp_right_le {E₁ E₂ G : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {L : E₁ →L[ℝ] E₂} (hL : ‖L‖ ≤ 1) {f : E₂ → G} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (x : E₁) : ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (mod_cast le_top)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans <|
    mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hL)

/-! #### Forward bilinear map and lift to `CompletedProjectiveTensor` -/

private noncomputable def tensorMulProj1 (m n b : ℕ) :
    ((Fin m → ℝ) × (Fin (n + b) → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin n → ℝ)) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (splitRealTorusLIE m n b).symm.toContinuousLinearMap

private noncomputable def tensorMulProj2 (m n b : ℕ) :
    ((Fin m → ℝ) × (Fin (n + b) → ℝ)) →L[ℝ] (Fin b → ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (splitRealTorusLIE m n b).symm.toContinuousLinearMap

private lemma norm_tensorMulProj1_le (m n b : ℕ) : ‖tensorMulProj1 m n b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    rw [one_mul]; exact (norm_fst_le _).trans_eq ((splitRealTorusLIE m n b).symm.norm_map q)

private lemma norm_tensorMulProj2_le (m n b : ℕ) : ‖tensorMulProj2 m n b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    rw [one_mul]; exact (norm_snd_le _).trans_eq ((splitRealTorusLIE m n b).symm.norm_map q)

private lemma decayBound_tensorMul {b : ℕ} (f : ElemAbelianSchwartz m n r F)
    (g : SmoothTorus (Fin b)) (k N : ℕ) :
    DecayBound k N ((2 : ℝ) ^ N * seminorm k N f * SmoothTorus.derivSeminorm N g)
      (fun p : ElemAbelianModel m (n + b) r F ↦
        f (p.1, ((splitTorusEquiv n b).symm p.2.1).1, p.2.2.1, p.2.2.2) *
          g ((splitTorusEquiv n b).symm p.2.1).2) := by
  rw [decayBound_iff]
  refine ⟨by positivity [apply_nonneg (seminorm k N) f,
      apply_nonneg (SmoothTorus.derivSeminorm N) g], fun x θ ν a j hj ↦ ?_⟩
  let P₁ := tensorMulProj1 m n b; let P₂ := tensorMulProj2 m n b
  have hlift : liftFun (fun p : ElemAbelianModel m (n + b) r F ↦
        f (p.1, ((splitTorusEquiv n b).symm p.2.1).1, p.2.2.1, p.2.2.2) *
          g ((splitTorusEquiv n b).symm p.2.1).2) ν a =
      fun q ↦ (f.lift ν a ∘ P₁) q * (g.lift ∘ P₂) q := funext fun ⟨_, _⟩ ↦ rfl
  rw [hlift]
  have hD1 (i : ℕ) (hi : i ≤ N) :
      (weight x ν) ^ k * ‖iteratedFDeriv ℝ i (f.lift ν a ∘ P₁) (x, θ)‖ ≤ seminorm k N f :=
    (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_right_le (norm_tensorMulProj1_le m n b)
      (f.contDiff_lift ν a) i (x, θ)) (pow_nonneg (weight_nonneg x ν) k)).trans
      (weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N i hi f x
        (fun i' ↦ θ (Fin.castAdd b i')) ν a)
  have hD2 (l : ℕ) (hl : l ≤ N) :
      ‖iteratedFDeriv ℝ l (g.lift ∘ P₂) (x, θ)‖ ≤ SmoothTorus.derivSeminorm N g :=
    (norm_iteratedFDeriv_comp_right_le (norm_tensorMulProj2_le m n b) g.contDiff_lift l
      (x, θ)).trans (SmoothTorus.norm_iteratedFDeriv_lift_le_derivSeminorm N l hl g (P₂ (x, θ)))
  calc _ ≤ (weight x ν) ^ k * _ :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_mul_le ((f.contDiff_lift ν a).comp P₁.contDiff)
          (g.contDiff_lift.comp P₂.contDiff) (x, θ) (n := j) (mod_cast le_top))
          (pow_nonneg (weight_nonneg x ν) k)
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (((weight x ν) ^ k * ‖iteratedFDeriv ℝ i (f.lift ν a ∘ P₁) (x, θ)‖) *
            ‖iteratedFDeriv ℝ (j - i) (g.lift ∘ P₂) (x, θ)‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (seminorm k N f * SmoothTorus.derivSeminorm N g) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul (hD1 i ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hj))
            (hD2 (j - i) ((Nat.sub_le j i).trans hj)) (norm_nonneg _) (apply_nonneg _ _))
          (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ j * (seminorm k N f * SmoothTorus.derivSeminorm N g) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ N * seminorm k N f * SmoothTorus.derivSeminorm N g := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj)
          (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

/-- Canonical `ℂ`-bilinear product map sending `(f, g)` to
`(x, θ, ν, a) ↦ f (x, θ₁, ν, a) * g θ₂` under `splitTorusEquiv n b`. -/
noncomputable def tensorMul (b : ℕ) :
    ElemAbelianSchwartz m n r F →ₗ[ℂ] SmoothTorus (Fin b) →ₗ[ℂ]
      ElemAbelianSchwartz m (n + b) r F where
  toFun f :=
    { toFun := fun g ↦
        ⟨fun p ↦ f (p.1, ((splitTorusEquiv n b).symm p.2.1).1, p.2.2.1, p.2.2.2) *
            g ((splitTorusEquiv n b).symm p.2.1).2,
          fun ν a ↦ by
            have hlift : liftFun (fun p : ElemAbelianModel m (n + b) r F ↦
                  f (p.1, ((splitTorusEquiv n b).symm p.2.1).1, p.2.2.1, p.2.2.2) *
                    g ((splitTorusEquiv n b).symm p.2.1).2) ν a =
                (f.lift ν a ∘ tensorMulProj1 m n b) * (g.lift ∘ tensorMulProj2 m n b) :=
              funext fun ⟨_, _⟩ ↦ rfl
            exact hlift ▸ ((f.contDiff_lift ν a).comp (tensorMulProj1 m n b).contDiff).mul
              (g.contDiff_lift.comp (tensorMulProj2 m n b).contDiff),
          fun k N ↦ ⟨_, fun x θ ν a _ hj ↦ (decayBound_tensorMul f g k N).bound x θ ν a hj⟩⟩
      map_add' := fun g₁ g₂ ↦ by ext p; simp [mul_add]
      map_smul' := fun c g ↦ by ext p; simp [mul_left_comm] }
  map_add' f₁ f₂ := by ext g p; simp [add_mul]
  map_smul' c f := by ext g p; simp [mul_assoc]

@[simp, grind =] theorem tensorMul_apply {b : ℕ} (f : ElemAbelianSchwartz m n r F)
    (g : SmoothTorus (Fin b)) (p : ElemAbelianModel m (n + b) r F) :
    tensorMul b f g p =
      f (p.1, ((splitTorusEquiv n b).symm p.2.1).1, p.2.2.1, p.2.2.2) *
        g ((splitTorusEquiv n b).symm p.2.1).2 := (rfl)

theorem seminorm_tensorMul_le {b : ℕ} (k N : ℕ) (f : ElemAbelianSchwartz m n r F)
    (g : SmoothTorus (Fin b)) :
    seminorm k N (tensorMul b f g) ≤
      (2 : ℝ) ^ N * seminorm k N f * SmoothTorus.derivSeminorm N g :=
  seminorm_le_iff.2 (decayBound_tensorMul f g k N)

private noncomputable def tensorTorusProjCLM (b : ℕ) :
    ProjectiveTensor ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b)) →L[ℂ]
      ElemAbelianSchwartz m (n + b) r F where
  toLinearMap :=
    (TensorProduct.lift (tensorMul (m := m) (n := n) (r := r) (F := F) b)).comp
      (ProjectiveTensor.equiv ℂ _ _).toLinearMap
  cont := WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms withSeminorms _
    fun ⟨k, N⟩ ↦ ⟨{(⟨seminormFamily (k, N), withSeminorms.continuous_seminorm (k, N)⟩,
        ⟨SmoothTorus.derivSeminorm N, SmoothTorus.withSeminorms.continuous_seminorm N⟩)},
      (2 : ℝ≥0) ^ N, fun u ↦ by
        rw [Finset.sup_singleton]
        have hfam : seminormFamily (m := m) (n := n) (r := r) (F := F) (k, N) = seminorm k N := by
          ext f; exact seminormFamily_apply k N f
        have hfam2 : seminormFamily (m := m) (n := n + b) (r := r) (F := F) (k, N) =
            seminorm k N := by
          ext f; exact seminormFamily_apply k N f
        change seminormFamily (k, N) _ ≤ ((2 : ℝ) ^ N) *
          (seminormFamily (k, N)).projectiveTensor (SmoothTorus.derivSeminorm N) u.toTensorProduct
        rw [hfam, hfam2]
        exact Seminorm.apply_lift_le_mul_projectiveTensor (seminorm k N)
          (SmoothTorus.derivSeminorm N) (seminorm k N) (tensorMul b) (seminorm_tensorMul_le k N)
          u.toTensorProduct⟩

/-- Canonical continuous linear map from the completed projective tensor product
`ElemAbelianSchwartz m n r F ⊗̂_π SmoothTorus (Fin b)` into `ElemAbelianSchwartz m (n + b) r F`. -/
noncomputable def tensorTorusToElem (b : ℕ) :
    CompletedProjectiveTensor ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b)) →L[ℂ]
      ElemAbelianSchwartz m (n + b) r F := (tensorTorusProjCLM b).fromCompletion

theorem tensorTorusToElem_tmul {b : ℕ} (f : ElemAbelianSchwartz m n r F)
    (g : SmoothTorus (Fin b)) :
    tensorTorusToElem b (CompletedProjectiveTensor.tmul ℂ _ _ f g) = tensorMul b f g := by
  rw [CompletedProjectiveTensor.tmul_apply]
  exact ContinuousLinearMap.fromCompletion_apply_coe (tensorTorusProjCLM b) _

/-! #### Torus Fourier-slice operators and inverse map -/

private noncomputable def inlRealTorus (m n b : ℕ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin (n + b) → ℝ)) :=
  (splitRealTorusLIE m n b).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ ((Fin m → ℝ) × (Fin n → ℝ)) (Fin b → ℝ))

private noncomputable def inrRealTorus (m n b : ℕ) :
    (Fin b → ℝ) →L[ℝ] ((Fin m → ℝ) × (Fin (n + b) → ℝ)) :=
  (splitRealTorusLIE m n b).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ((Fin m → ℝ) × (Fin n → ℝ)) (Fin b → ℝ))

private lemma norm_inlRealTorus_le (m n b : ℕ) : ‖inlRealTorus m n b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [one_mul]; change ‖splitRealTorusLIE m n b (p, 0)‖ ≤ ‖p‖
    rw [(splitRealTorusLIE m n b).norm_map]; simp [Prod.norm_def]

private lemma norm_inrRealTorus_le (m n b : ℕ) : ‖inrRealTorus m n b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y₂ ↦ by
    rw [one_mul]; change ‖splitRealTorusLIE m n b (0, y₂)‖ ≤ ‖y₂‖
    rw [(splitRealTorusLIE m n b).norm_map]; simp [Prod.norm_def]

private lemma splitRealTorusLIE_eq_add {b : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ)) (y₂ : Fin b → ℝ) :
    splitRealTorusLIE m n b (p, y₂) = inlRealTorus m n b p + inrRealTorus m n b y₂ := by
  change splitRealTorusLIE m n b (p, y₂) =
    splitRealTorusLIE m n b (p, 0) + splitRealTorusLIE m n b (0, y₂)
  rw [← map_add]; simp

private noncomputable def torusFourierSliceFun {b : ℕ} (l : Fin b → ℤ)
    (h : ElemAbelianSchwartz m (n + b) r F) (p : ElemAbelianModel m n r F) : ℂ :=
  UnitAddTorus.mFourierCoeff
    (fun θ₂ : UnitAddTorus (Fin b) ↦
      h (p.1, splitTorusEquiv n b (p.2.1, θ₂), p.2.2.1, p.2.2.2)) l

private lemma contDiff_and_iteratedFDeriv_torusFourierSliceFun {b : ℕ} (l : Fin b → ℤ)
    (h : ElemAbelianSchwartz m (n + b) r F) (ν : Fin r → ℤ) (a : F) :
    ContDiff ℝ ∞ (liftFun (torusFourierSliceFun l h) ν a) ∧
    ∀ (j : ℕ) (p : (Fin m → ℝ) × (Fin n → ℝ)),
      iteratedFDeriv ℝ j (liftFun (torusFourierSliceFun l h) ν a) p =
        UnitAddTorus.mFourierCoeff
          (fun θ₂ : UnitAddTorus (Fin b) ↦
            (iteratedFDeriv ℝ j (h.lift ν a)
              (splitRealTorusLIE m n b (p, fun i ↦ (θ₂ i).out))).compContinuousLinearMap
                (fun _ : Fin j ↦ inlRealTorus m n b)) l := by
  let H := (Fin m → ℝ) × (Fin n → ℝ)
  let Φ : UnitAddTorus (Fin b) → H → ℂ := fun θ₂ p ↦
    UnitAddTorus.mFourier (-l) θ₂ •
      h (p.1, splitTorusEquiv n b (fun i ↦ (p.2 i : UnitAddCircle), θ₂), ν, a)
  have hΦ_lift (y₂ : Fin b → ℝ) : Φ (fun i ↦ (y₂ i : UnitAddCircle)) =
      UnitAddTorus.mFourier (-l) (fun i ↦ (y₂ i : UnitAddCircle)) •
        fun p : H ↦ h.lift ν a (inlRealTorus m n b p + inrRealTorus m n b y₂) :=
    funext fun ⟨_, _⟩ ↦ by
      simp only [Φ, Pi.smul_apply, ← splitRealTorusLIE_eq_add, lift_apply, coe_splitRealTorusLIE]
      rfl
  have hΦ_smooth (θ₂ : UnitAddTorus (Fin b)) : ContDiff ℝ ∞ (Φ θ₂) := by
    obtain ⟨y₂, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ₂; rw [hΦ_lift y₂]
    exact ((h.contDiff_lift ν a).comp
      ((inlRealTorus m n b).contDiff.add contDiff_const)).const_smul (R := ℂ) _
  have hΦ_deriv (j : ℕ) (y₂ : Fin b → ℝ) (p : H) :
      iteratedFDeriv ℝ j (Φ (fun i ↦ (y₂ i : UnitAddCircle))) p =
        UnitAddTorus.mFourier (-l) (fun i ↦ (y₂ i : UnitAddCircle)) •
          (iteratedFDeriv ℝ j (h.lift ν a)
            (splitRealTorusLIE m n b (p, y₂))).compContinuousLinearMap
              (fun _ : Fin j ↦ inlRealTorus m n b) := by
    rw [hΦ_lift y₂]
    let g₂ := fun z ↦ h.lift ν a (z + inrRealTorus m n b y₂)
    have hg₂ : ContDiff ℝ ∞ g₂ := (h.contDiff_lift ν a).comp (contDiff_id.add contDiff_const)
    change iteratedFDeriv ℝ j (UnitAddTorus.mFourier (-l) (fun i ↦ (y₂ i : UnitAddCircle)) •
      (g₂ ∘ inlRealTorus m n b)) p = _
    rw [iteratedFDeriv_const_smul_apply
      ((hg₂.comp (inlRealTorus m n b).contDiff).contDiffAt.of_le (mod_cast le_top))]; congr 1
    rw [(inlRealTorus m n b).iteratedFDeriv_comp_right hg₂ p (mod_cast le_top),
      iteratedFDeriv_comp_add_right, ← splitRealTorusLIE_eq_add]
  have hjet_cont (j : ℕ) :
      Continuous (fun q : UnitAddTorus (Fin b) × H ↦ iteratedFDeriv ℝ j (Φ q.1) q.2) := by
    have hq : IsOpenQuotientMap (Prod.map
        (fun y₂ : Fin b → ℝ ↦ fun i ↦ (y₂ i : UnitAddCircle)) (id : H → H)) :=
      ⟨Function.Surjective.prodMap TauCeti.UnitAddTorus.surjective_coe Function.surjective_id,
        TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous.prodMap continuous_id,
        TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isOpenMap.prodMap IsOpenMap.id⟩
    rw [hq.isQuotientMap.continuous_iff]
    have heq : (fun q : (Fin b → ℝ) × H ↦
          iteratedFDeriv ℝ j (Φ (fun i ↦ (q.1 i : UnitAddCircle))) q.2) =
        fun q : (Fin b → ℝ) × H ↦
          UnitAddTorus.mFourier (-l) (fun i ↦ (q.1 i : UnitAddCircle)) •
            ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
              (fun _ : Fin j ↦ inlRealTorus m n b)
              (iteratedFDeriv ℝ j (h.lift ν a) (splitRealTorusLIE m n b (q.2, q.1))) :=
      funext fun ⟨y₂, p⟩ ↦ hΦ_deriv j y₂ p
    change Continuous (fun q : (Fin b → ℝ) × H ↦
      iteratedFDeriv ℝ j (Φ (fun i ↦ (q.1 i : UnitAddCircle))) q.2)
    rw [heq]
    exact ((UnitAddTorus.mFourier (-l)).continuous.comp
      (TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous.comp continuous_fst)).smul
      ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
        (fun _ : Fin j ↦ inlRealTorus m n b)).continuous.comp
        (((h.contDiff_lift ν a).continuous_iteratedFDeriv (mod_cast le_top)).comp
          ((splitRealTorusLIE m n b).continuous.comp (continuous_snd.prodMk continuous_fst))))
  have hlift_eq : liftFun (torusFourierSliceFun l h) ν a =
      fun p : H ↦ ∫ θ₂ : UnitAddTorus (Fin b), Φ θ₂ p := funext fun p ↦ by
    simp only [liftFun_apply, torusFourierSliceFun,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Φ]
  refine ⟨hlift_eq ▸ contDiffOn_univ.1 (TauCeti.contDiffOn_integral_of_continuous_jets
      (μ := volume) isOpen_univ (fun θ₂ ↦ (hΦ_smooth θ₂).contDiffOn)
      (fun j ↦ (hjet_cont j).continuousOn)), fun j p ↦ ?_⟩
  rw [hlift_eq, TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := volume) isOpen_univ
    (fun θ₂ ↦ (hΦ_smooth θ₂).contDiffOn) (fun k ↦ (hjet_cont k).continuousOn) j (mem_univ p),
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  congr 1; funext θ₂
  have hcoe : (fun i : Fin b ↦ (((θ₂ i).out : ℝ) : UnitAddCircle)) = θ₂ := funext fun i ↦ by simp
  simpa [hcoe] using hΦ_deriv j (fun i ↦ (θ₂ i).out) p

private lemma decayBound_torusFourierSliceFun {b : ℕ} (l : Fin b → ℤ)
    (h : ElemAbelianSchwartz m (n + b) r F) (p_exp k N : ℕ) :
    DecayBound k N ((2 : ℝ) ^ (p_exp + 1) * seminorm k (p_exp + N) h / (1 + ‖l‖) ^ p_exp)
      (torusFourierSliceFun l h) := by
  have hpos_l : 0 < (1 + ‖l‖) ^ p_exp := pow_pos (by linarith [norm_nonneg l]) p_exp
  rw [decayBound_iff]
  refine ⟨div_nonneg (mul_nonneg (by positivity) (apply_nonneg _ _)) hpos_l.le,
    fun x θ₁ ν a j hj ↦ ?_⟩
  rw [le_div_iff₀ hpos_l, mul_comm, ← mul_assoc, mul_comm ((1 + ‖l‖) ^ p_exp),
    (contDiff_and_iteratedFDeriv_torusFourierSliceFun l h ν a).2 j (x, θ₁)]
  let G : UnitAddTorus (Fin b) → JetSpace m n j := fun θ₂ ↦
    (iteratedFDeriv ℝ j (h.lift ν a)
      (splitRealTorusLIE m n b ((x, θ₁), fun i ↦ (θ₂ i).out))).compContinuousLinearMap
        (fun _ : Fin j ↦ inlRealTorus m n b)
  let compL := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℂ)
    (fun _ : Fin j ↦ inlRealTorus m n b)
  have hcompL_norm : ‖compL‖ ≤ 1 :=
    (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℂ
      (fun _ : Fin j ↦ inlRealTorus m n b)).trans <|
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_inlRealTorus_le m n b)
  have hG_lift : (fun y₂ : Fin b → ℝ ↦ G (fun i ↦ (y₂ i : UnitAddCircle))) =
      fun y₂ : Fin b → ℝ ↦
        compL (iteratedFDeriv ℝ j (h.lift ν a)
          (inlRealTorus m n b (x, θ₁) + inrRealTorus m n b y₂)) := funext fun y₂ ↦ by
    obtain ⟨k_int, hk_int⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1
      (funext fun i : Fin b ↦ by simp :
        (fun i ↦ (y₂ i : UnitAddCircle)) =
          fun i ↦ (((y₂ i : UnitAddCircle).out : ℝ) : UnitAddCircle))
    have hshift_eq : splitRealTorusLIE m n b ((x, θ₁), fun i ↦ (y₂ i : UnitAddCircle).out) =
        splitRealTorusLIE m n b ((x, θ₁), y₂) +
          ((0 : Fin m → ℝ), fun t : Fin (n + b) ↦
            ((Sum.elim (0 : Fin n → ℤ) k_int (finSumFinEquiv.symm t) : ℤ) : ℝ)) := by
      refine Prod.ext (by simp [splitRealTorusLIE]) (funext fun t ↦ ?_)
      change Sum.elim θ₁ (fun i ↦ (y₂ i : UnitAddCircle).out) (finSumFinEquiv.symm t) =
        Sum.elim θ₁ y₂ (finSumFinEquiv.symm t) +
          ((Sum.elim (0 : Fin n → ℤ) k_int (finSumFinEquiv.symm t) : ℤ) : ℝ)
      rw [hk_int]; rcases finSumFinEquiv.symm t with i | s <;> simp
    have hper_deriv := ((periodic_liftFun h ν a
      (fun t ↦ Sum.elim (0 : Fin n → ℤ) k_int (finSumFinEquiv.symm t))).iteratedFDeriv
        (𝕜 := ℝ) j) (splitRealTorusLIE m n b ((x, θ₁), y₂))
    change compL (iteratedFDeriv ℝ j (liftFun (⇑h) ν a)
      (splitRealTorusLIE m n b ((x, θ₁), fun i ↦ (y₂ i : UnitAddCircle).out))) = _
    rw [hshift_eq, hper_deriv, ← splitRealTorusLIE_eq_add]; rfl
  have hG_smooth : ContDiff ℝ ∞ (fun y₂ : Fin b → ℝ ↦ G (fun i ↦ (y₂ i : UnitAddCircle))) :=
    hG_lift ▸ compL.contDiff.comp
      (((h.contDiff_lift ν a).iteratedFDeriv_right (mod_cast le_top)).comp
        (contDiff_const.add (inrRealTorus m n b).contDiff))
  set M := seminorm k (p_exp + N) h / (weight x ν) ^ k
  have hG_deriv_bound (q : ℕ) (hq : q ≤ p_exp) (y₂ : Fin b → ℝ) :
      ‖iteratedFDeriv ℝ q (fun z : Fin b → ℝ ↦ G (fun i ↦ (z i : UnitAddCircle))) y₂‖ ≤ M := by
    rw [hG_lift]
    let g₃ := fun w ↦ iteratedFDeriv ℝ j (h.lift ν a) (inlRealTorus m n b (x, θ₁) + w)
    have hg₃ : ContDiff ℝ ∞ g₃ :=
      ((h.contDiff_lift ν a).iteratedFDeriv_right (m := ∞) (by simp)).comp
        (contDiff_const.add contDiff_id)
    have hcomp1 := compL.norm_iteratedFDeriv_comp_left (f := g₃ ∘ inrRealTorus m n b) (x := y₂)
      (n := q) (hg₃.comp (inrRealTorus m n b).contDiff).contDiffAt (mod_cast le_top)
    have hcomp2 : ‖iteratedFDeriv ℝ q (g₃ ∘ inrRealTorus m n b) y₂‖ ≤
        ‖iteratedFDeriv ℝ (q + j) (h.lift ν a) (splitRealTorusLIE m n b ((x, θ₁), y₂))‖ := by
      refine (norm_iteratedFDeriv_comp_right_le (norm_inrRealTorus_le m n b) hg₃ q y₂).trans_eq ?_
      rw [iteratedFDeriv_comp_add_left, ← splitRealTorusLIE_eq_add,
        norm_iteratedFDeriv_iteratedFDeriv]
    have hstep : ‖iteratedFDeriv ℝ (q + j) (h.lift ν a) (splitRealTorusLIE m n b ((x, θ₁), y₂))‖ ≤
        M := by
      rw [le_div_iff₀ (pow_pos (weight_pos x ν) k), mul_comm]
      exact weight_pow_mul_norm_iteratedFDeriv_le_seminorm k (p_exp + N) (q + j)
        (Nat.add_le_add hq hj) h x (splitRealTorusLIE m n b ((x, θ₁), y₂)).2 ν a
    exact (hcomp1.trans (mul_le_mul hcompL_norm hcomp2 (norm_nonneg _) zero_le_one)).trans
      (by simpa using hstep)
  have hM0 : ‖UnitAddTorus.mFourierCoeff G l‖ ≤ M :=
    TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ by
      obtain ⟨y₂, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
      simpa [norm_iteratedFDeriv_zero] using hG_deriv_bound 0 (Nat.zero_le _) y₂) l
  have hMp : ‖l‖ ^ p_exp * ‖UnitAddTorus.mFourierCoeff G l‖ ≤ M := by
    have hpi : (0 : ℝ) ≤ 2 * Real.pi - 1 := by linarith [Real.two_le_pi]
    refine le_trans ?_ (TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le
      (hG_smooth.of_le (mod_cast le_top)) (hG_deriv_bound p_exp le_rfl) l)
    gcongr; nlinarith [mul_nonneg hpi (norm_nonneg l)]
  set c := ‖UnitAddTorus.mFourierCoeff G l‖
  have hcomb : (1 + ‖l‖) ^ p_exp * c ≤ (2 : ℝ) ^ (p_exp + 1) * M := by
    calc (1 + ‖l‖) ^ p_exp * c
        ≤ (2 : ℝ) ^ p_exp * (1 + ‖l‖ ^ p_exp) * c :=
          mul_le_mul_of_nonneg_right (one_add_pow_le_two_pow_mul (norm_nonneg l) p_exp)
            (norm_nonneg _)
      _ = (2 : ℝ) ^ p_exp * (c + ‖l‖ ^ p_exp * c) := by ring
      _ ≤ (2 : ℝ) ^ p_exp * (M + M) := by gcongr
      _ = (2 : ℝ) ^ (p_exp + 1) * M := by ring
  have hw_pos : 0 < (weight x ν) ^ k := pow_pos (weight_pos x ν) k
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hcomb hw_pos.le).trans_eq
    (by simp only [M]; field_simp [hw_pos.ne'])

private lemma smooth_torusSlice {b : ℕ} (h : ElemAbelianSchwartz m (n + b) r F)
    (x : Fin m → ℝ) (θ₁ : UnitAddTorus (Fin n)) (ν : Fin r → ℤ) (a : F) :
    (fun θ₂ : UnitAddTorus (Fin b) ↦ h (x, splitTorusEquiv n b (θ₁, θ₂), ν, a)) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin b) := by
  obtain ⟨y₁, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe θ₁
  refine TauCeti.UnitAddTorus.mem_smoothFunctions.2 ?_
  have heq : (fun y₂ : Fin b → ℝ ↦ h (x, splitTorusEquiv n b
        (fun i ↦ (y₁ i : UnitAddCircle), fun j ↦ (y₂ j : UnitAddCircle)), ν, a)) =
      fun y₂ ↦ h.lift ν a (inlRealTorus m n b (x, y₁) + inrRealTorus m n b y₂) :=
    funext fun y₂ ↦ by
      simp only [← splitRealTorusLIE_eq_add, lift_apply, coe_splitRealTorusLIE]; rfl
  exact heq ▸ (h.contDiff_lift ν a).comp (contDiff_const.add (inrRealTorus m n b).contDiff)

/-- The `l`-th `𝕋^b`-Fourier slice operator
`ElemAbelianSchwartz m (n + b) r F →L[ℂ] ElemAbelianSchwartz m n r F`. -/
noncomputable def torusFourierSliceCLM {b : ℕ} (l : Fin b → ℤ) :
    ElemAbelianSchwartz m (n + b) r F →L[ℂ] ElemAbelianSchwartz m n r F := by
  let toLM : ElemAbelianSchwartz m (n + b) r F →ₗ[ℂ] ElemAbelianSchwartz m n r F :=
    { toFun := fun h ↦
        ⟨torusFourierSliceFun l h,
          fun ν a ↦ (contDiff_and_iteratedFDeriv_torusFourierSliceFun l h ν a).1,
          fun k N ↦ ⟨_, fun x θ ν a _ hj ↦
            (decayBound_torusFourierSliceFun l h 0 k N).bound x θ ν a hj⟩⟩
      map_add' := fun h₁ h₂ ↦ by
        ext ⟨x, θ₁, ν, a⟩
        exact UnitAddTorus.mFourierCoeff_add
          (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions (smooth_torusSlice h₁ x θ₁ ν a))
          (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions (smooth_torusSlice h₂ x θ₁ ν a)) l
      map_smul' := fun c h ↦ by
        ext ⟨x, θ₁, ν, a⟩; exact UnitAddTorus.mFourierCoeff_smul (E := ℂ) c _ l }
  exact
    { toLinearMap := toLM
      cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms toLM
        fun ⟨k, N⟩ ↦ ⟨{(k, N)}, 2, fun h ↦ by
          rw [Finset.sup_singleton]
          have h0 := decayBound_torusFourierSliceFun l h 0 k N
          rw [pow_zero, div_one, zero_add, zero_add, pow_one] at h0
          simp only [Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
            NNReal.coe_ofNat, seminormFamily_apply]
          exact seminorm_le_iff.2 h0⟩ }

@[simp, grind =] theorem torusFourierSliceCLM_apply {b : ℕ} (l : Fin b → ℤ)
    (h : ElemAbelianSchwartz m (n + b) r F) (p : ElemAbelianModel m n r F) :
    torusFourierSliceCLM l h p =
      UnitAddTorus.mFourierCoeff
        (fun θ₂ : UnitAddTorus (Fin b) ↦
          h (p.1, splitTorusEquiv n b (p.2.1, θ₂), p.2.2.1, p.2.2.2)) l := (rfl)

theorem one_add_norm_pow_mul_seminorm_torusFourierSliceCLM_le {b : ℕ} (p k N : ℕ)
    (l : Fin b → ℤ) (h : ElemAbelianSchwartz m (n + b) r F) :
    (1 + ‖l‖) ^ p * seminorm k N (torusFourierSliceCLM l h) ≤
      (2 : ℝ) ^ (p + 1) * seminorm k (p + N) h := by
  have hpos : 0 < (1 + ‖l‖) ^ p := pow_pos (by linarith [norm_nonneg l]) p
  have hle : seminorm k N (torusFourierSliceCLM l h) ≤
      (2 : ℝ) ^ (p + 1) * seminorm k (p + N) h / (1 + ‖l‖) ^ p :=
    seminorm_le_iff.2 (decayBound_torusFourierSliceFun l h p k N)
  rwa [le_div_iff₀ hpos, mul_comm] at hle

@[simp] theorem torusFourierSliceCLM_tensorMul {b : ℕ} (l : Fin b → ℤ)
    (f : ElemAbelianSchwartz m n r F) (g : SmoothTorus (Fin b)) :
    torusFourierSliceCLM l (tensorMul b f g) = SmoothTorus.mFourierCoeffCLM l g • f := by
  ext ⟨x, θ₁, ν, a⟩
  simp only [torusFourierSliceCLM_apply, tensorMul_apply,
    ContinuousAddEquiv.symm_apply_apply, coe_smul, Pi.smul_apply, smul_eq_mul,
    SmoothTorus.mFourierCoeffCLM_apply]
  have hfn : (fun θ₂ : UnitAddTorus (Fin b) ↦ f (x, θ₁, ν, a) * g θ₂) =
      f (x, θ₁, ν, a) • (g : UnitAddTorus (Fin b) → ℂ) := rfl
  rw [hfn, UnitAddTorus.mFourierCoeff_smul, smul_eq_mul, mul_comm]

private lemma term_seminorm_bound {b : ℕ} (M : ℕ) (h : ElemAbelianSchwartz m (n + b) r F)
    (l : Fin b → ℤ) :
    CompletedProjectiveTensor.seminorm (withSeminorms_diag.continuous_seminorm M)
        (SmoothTorus.withSeminorms.continuous_seminorm M)
        (CompletedProjectiveTensor.tmul ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b))
          (torusFourierSliceCLM l h) (SmoothTorus.mFourier l)) ≤
      ((max 1 (2 * Real.pi * b)) ^ M * (2 : ℝ) ^ (M + b + 2) *
        seminorm M (M + b + 1 + M) h) * ((1 + ‖l‖) ^ (b + 1))⁻¹ := by
  set R : ℝ := max 1 (2 * Real.pi * b)
  have hR1 : 1 ≤ R := le_max_left _ _; have hR2 : 2 * Real.pi * b ≤ R := le_max_right _ _
  have hfour : SmoothTorus.derivSeminorm M (SmoothTorus.mFourier l) ≤ R ^ M * (1 + ‖l‖) ^ M := by
    have h1 := SmoothTorus.derivSeminorm_mFourier_le M l; rw [Fintype.card_fin] at h1
    have h2 : 1 + 2 * Real.pi * b * ‖l‖ ≤ R * (1 + ‖l‖) := by
      rw [mul_add, mul_one]; exact add_le_add hR1 (mul_le_mul_of_nonneg_right hR2 (norm_nonneg l))
    exact h1.trans ((pow_le_pow_left₀ (by positivity) h2 M).trans_eq (mul_pow R (1 + ‖l‖) M))
  have hpos_b : 0 < (1 + ‖l‖) ^ (b + 1) := pow_pos (by linarith [norm_nonneg l]) (b + 1)
  have hdec : seminorm M M (torusFourierSliceCLM l h) * (1 + ‖l‖) ^ M ≤
      (2 : ℝ) ^ (M + b + 2) * seminorm M (M + b + 1 + M) h * ((1 + ‖l‖) ^ (b + 1))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos_b]
    calc _ = (1 + ‖l‖) ^ (M + b + 1) * seminorm M M (torusFourierSliceCLM l h) := by
          rw [add_assoc, pow_add]; ring
      _ ≤ (2 : ℝ) ^ (M + b + 1 + 1) * seminorm M (M + b + 1 + M) h :=
          one_add_norm_pow_mul_seminorm_torusFourierSliceCLM_le (M + b + 1) M M l h
      _ = _ := by congr 2
  calc _ ≤ seminorm M M (torusFourierSliceCLM l h) *
          SmoothTorus.derivSeminorm M (SmoothTorus.mFourier l) :=
        CompletedProjectiveTensor.seminorm_tmul_le _ _ _ _
    _ ≤ seminorm M M (torusFourierSliceCLM l h) * (R ^ M * (1 + ‖l‖) ^ M) :=
        mul_le_mul_of_nonneg_left hfour (apply_nonneg _ _)
    _ = R ^ M * (seminorm M M (torusFourierSliceCLM l h) * (1 + ‖l‖) ^ M) := by ring
    _ ≤ R ^ M * ((2 : ℝ) ^ (M + b + 2) * seminorm M (M + b + 1 + M) h *
          ((1 + ‖l‖) ^ (b + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left hdec (pow_nonneg (zero_le_one.trans hR1) M)
    _ = _ := by ring

private lemma withSeminorms_tensorTorus (b : ℕ) :
    WithSeminorms (fun M : ℕ ↦ CompletedProjectiveTensor.seminorm
      ((withSeminorms_diag (m := m) (n := n) (r := r) (F := F)).continuous_seminorm M)
      ((SmoothTorus.withSeminorms (d := Fin b)).continuous_seminorm M)) :=
  withSeminorms_diag.completedProjectiveTensor_monotone
    SmoothTorus.withSeminorms monotone_seminorm_diag SmoothTorus.monotone_derivSeminorm

private lemma summable_elemToTensorTorus {b : ℕ} (h : ElemAbelianSchwartz m (n + b) r F) :
    Summable fun l : Fin b → ℤ ↦
      CompletedProjectiveTensor.tmul ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b))
        (torusFourierSliceCLM l h) (SmoothTorus.mFourier l) := by
  refine (withSeminorms_tensorTorus (m := m) (n := n) (r := r) (F := F)
    b).summable_of_summable_seminorm fun M ↦ ?_
  have hlat : Summable fun l : Fin b → ℤ ↦ ((1 + ‖l‖) ^ (b + 1))⁻¹ := by
    simpa [Fintype.card_fin] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin b)
  exact Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (term_seminorm_bound M h)
    (hlat.mul_left _)

/-- Inverse continuous linear map sending `h` to `∑' l, torusFourierSliceCLM l h ⊗̂ mFourier l`. -/
noncomputable def elemToTensorTorus (b : ℕ) :
    ElemAbelianSchwartz m (n + b) r F →L[ℂ]
      CompletedProjectiveTensor ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b)) := by
  let toLM : ElemAbelianSchwartz m (n + b) r F →ₗ[ℂ]
      CompletedProjectiveTensor ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b)) :=
    { toFun := fun h ↦ ∑' l : Fin b → ℤ, CompletedProjectiveTensor.tmul ℂ _ _
        (torusFourierSliceCLM l h) (SmoothTorus.mFourier l)
      map_add' := fun h₁ h₂ ↦ by
        rw [← (summable_elemToTensorTorus h₁).tsum_add (summable_elemToTensorTorus h₂)]
        congr 1; funext l; simp only [map_add, LinearMap.add_apply]
      map_smul' := fun c h ↦ by
        simp only [RingHom.id_apply]
        have heq : (fun l : Fin b → ℤ ↦ CompletedProjectiveTensor.tmul ℂ
              (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b))
              (torusFourierSliceCLM l (c • h)) (SmoothTorus.mFourier l)) =
            fun l : Fin b → ℤ ↦ c • CompletedProjectiveTensor.tmul ℂ
              (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b))
              (torusFourierSliceCLM l h) (SmoothTorus.mFourier l) :=
          funext fun l ↦ by simp only [map_smul, LinearMap.smul_apply]
        exact heq ▸ ((summable_elemToTensorTorus h).hasSum.const_smul c).tsum_eq }
  have hwith := withSeminorms_tensorTorus (m := m) (n := n) (r := r) (F := F) b
  have hlat : Summable fun l : Fin b → ℤ ↦ ((1 + ‖l‖) ^ (b + 1))⁻¹ := by
    simpa [Fintype.card_fin] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin b)
  exact
    { toLinearMap := toLM
      cont := WithSeminorms.continuous_of_isBounded withSeminorms hwith toLM fun M ↦ by
        set R : ℝ := max 1 (2 * Real.pi * b)
        set L : ℝ := ∑' l : Fin b → ℤ, ((1 + ‖l‖) ^ (b + 1))⁻¹
        have hL_nn : 0 ≤ L := tsum_nonneg fun _ ↦ by positivity
        have hR_nn : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
        let C : ℝ≥0 := Real.toNNReal (R ^ M * (2 : ℝ) ^ (M + b + 2) * L)
        have hC : (C : ℝ) = R ^ M * (2 : ℝ) ^ (M + b + 2) * L :=
          Real.coe_toNNReal _ (by positivity)
        refine ⟨{(M, M + b + 1 + M)}, C, fun h ↦ ?_⟩
        rw [Finset.sup_singleton]
        set q := CompletedProjectiveTensor.seminorm
          (withSeminorms_diag (m := m) (n := n) (r := r) (F := F) |>.continuous_seminorm M)
          (SmoothTorus.withSeminorms (d := Fin b) |>.continuous_seminorm M)
        have hq_sum : Summable fun l : Fin b → ℤ ↦ q (CompletedProjectiveTensor.tmul ℂ
            (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b))
            (torusFourierSliceCLM l h) (SmoothTorus.mFourier l)) :=
          Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (term_seminorm_bound M h)
            (hlat.mul_left _)
        have h2 := Summable.tsum_le_tsum (term_seminorm_bound M h) hq_sum (hlat.mul_left _)
        rw [tsum_mul_left] at h2
        rw [Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul, seminormFamily_apply, hC]
        exact (Seminorm.map_tsum_le (hwith.continuous_seminorm M) hq_sum).trans
          (h2.trans_eq (by dsimp [R, L]; ring)) }

theorem hasSum_elemToTensorTorus {b : ℕ} (h : ElemAbelianSchwartz m (n + b) r F) :
    HasSum (fun l : Fin b → ℤ ↦ CompletedProjectiveTensor.tmul ℂ (ElemAbelianSchwartz m n r F)
      (SmoothTorus (Fin b)) (torusFourierSliceCLM l h) (SmoothTorus.mFourier l))
      (elemToTensorTorus b h) := (summable_elemToTensorTorus h).hasSum

theorem elemToTensorTorus_apply {b : ℕ} (h : ElemAbelianSchwartz m (n + b) r F) :
    elemToTensorTorus b h = ∑' l : Fin b → ℤ, CompletedProjectiveTensor.tmul ℂ
      (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b))
      (torusFourierSliceCLM l h) (SmoothTorus.mFourier l) := (rfl)

theorem tensorTorusToElem_elemToTensorTorus {b : ℕ} (h : ElemAbelianSchwartz m (n + b) r F) :
    tensorTorusToElem b (elemToTensorTorus b h) = h := by
  ext ⟨x, θ, ν, a⟩
  set θ₁ := ((splitTorusEquiv n b).symm θ).1; set θ₂ := ((splitTorusEquiv n b).symm θ).2
  let ev := (evalCLM (x, θ, ν, a)).comp (tensorTorusToElem b)
  have hsum1 := (hasSum_elemToTensorTorus h).map ev.toLinearMap.toAddMonoidHom ev.continuous
  let φ : SmoothTorus (Fin b) :=
    ⟨fun z ↦ h (x, splitTorusEquiv n b (θ₁, z), ν, a), smooth_torusSlice h x θ₁ ν a⟩
  have hsum2 := SmoothTorus.hasSum_clm_mFourier (SmoothTorus.evalCLM θ₂) φ
  rw [SmoothTorus.evalCLM_apply] at hsum2
  have hval : φ θ₂ = h (x, θ, ν, a) := by simp [φ, θ₁, θ₂]
  rw [← hval, ← evalCLM_apply (x, θ, ν, a)]
  exact hsum1.unique (hsum2.congr_fun fun l ↦ by
    change evalCLM (x, θ, ν, a) (tensorTorusToElem b (CompletedProjectiveTensor.tmul ℂ
        (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b))
        (torusFourierSliceCLM l h) (SmoothTorus.mFourier l))) =
      SmoothTorus.mFourierCoeffCLM l φ • SmoothTorus.evalCLM θ₂ (SmoothTorus.mFourier l)
    rw [tensorTorusToElem_tmul]; simp [φ, θ₁, θ₂])

theorem elemToTensorTorus_tensorTorusToElem {b : ℕ}
    (u : CompletedProjectiveTensor ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b))) :
    elemToTensorTorus b (tensorTorusToElem b u) = u := by
  have hcomp : (elemToTensorTorus (m := m) (n := n) (r := r) (F := F) b).comp
      (tensorTorusToElem b) = ContinuousLinearMap.id ℂ _ := by
    refine CompletedProjectiveTensor.continuousLinearMap_ext fun f g ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      tensorTorusToElem_tmul, elemToTensorTorus_apply, torusFourierSliceCLM_tensorMul]
    let Lf : SmoothTorus (Fin b) →L[ℂ]
        CompletedProjectiveTensor ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b)) :=
      { toLinearMap := CompletedProjectiveTensor.tmul ℂ _ _ f
        cont := (UniformSpace.Completion.continuous_coe _).comp
          (ProjectiveTensor.continuous_tmul_right (𝕜 := ℂ) f) }
    have hsm' : HasSum (fun l : Fin b → ℤ ↦ CompletedProjectiveTensor.tmul ℂ
        (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b))
        (SmoothTorus.mFourierCoeffCLM l g • f) (SmoothTorus.mFourier l))
        (CompletedProjectiveTensor.tmul ℂ (ElemAbelianSchwartz m n r F)
          (SmoothTorus (Fin b)) f g) :=
      (SmoothTorus.hasSum_clm_mFourier Lf g).congr_fun fun l ↦ by
        change CompletedProjectiveTensor.tmul ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b))
            (SmoothTorus.mFourierCoeffCLM l g • f) (SmoothTorus.mFourier l) =
          SmoothTorus.mFourierCoeffCLM l g • CompletedProjectiveTensor.tmul ℂ
            (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b)) f (SmoothTorus.mFourier l)
        rw [LinearMap.map_smul, LinearMap.smul_apply]
    exact hsm'.tsum_eq
  exact DFunLike.congr_fun hcomp u

/-- Completed projective tensor product splitting isomorphism with a torus factor:
`ElemAbelianSchwartz m n r F ⊗̂_π SmoothTorus (Fin b) ≃L[ℂ] ElemAbelianSchwartz m (n + b) r F`. -/
noncomputable def completedTensorTorusCLE (b : ℕ) :
    CompletedProjectiveTensor ℂ (ElemAbelianSchwartz m n r F) (SmoothTorus (Fin b)) ≃L[ℂ]
      ElemAbelianSchwartz m (n + b) r F where
  toLinearMap := (tensorTorusToElem b).toLinearMap
  invFun := elemToTensorTorus b
  left_inv := elemToTensorTorus_tensorTorusToElem
  right_inv := tensorTorusToElem_elemToTensorTorus
  continuous_toFun := (tensorTorusToElem b).continuous
  continuous_invFun := (elemToTensorTorus b).continuous

theorem completedTensorTorusCLE_tmul {b : ℕ} (f : ElemAbelianSchwartz m n r F)
    (g : SmoothTorus (Fin b)) :
    completedTensorTorusCLE b (CompletedProjectiveTensor.tmul ℂ _ _ f g) = tensorMul b f g :=
  tensorTorusToElem_tmul f g

@[simp, grind =] theorem completedTensorTorusCLE_symm_apply {b : ℕ}
    (h : ElemAbelianSchwartz m (n + b) r F) :
    (completedTensorTorusCLE b).symm h = elemToTensorTorus b h := (rfl)

/-- Concrete nontrivial witness for `completedTensorTorusCLE`. -/
theorem completedTensorTorusCLE_gaussianWitness_mFourier_zero {b : ℕ} (a₀ : F) :
    completedTensorTorusCLE (m := m) (n := n) (r := r) b
      (CompletedProjectiveTensor.tmul ℂ _ _
        (gaussianWitness a₀) (SmoothTorus.mFourier (0 : Fin b → ℤ))) (0, 0, 0, a₀) = 1 := by
  rw [completedTensorTorusCLE_tmul, tensorMul_apply]
  have h1 : ((splitTorusEquiv n b).symm (0 : UnitAddTorus (Fin (n + b)))).1 = 0 := rfl
  have h2 : ((splitTorusEquiv n b).symm (0 : UnitAddTorus (Fin (n + b)))).2 = 0 := rfl
  rw [h1, h2, gaussianWitness_apply_zero, SmoothTorus.mFourier_zero, SmoothTorus.coe_one,
    Pi.one_apply, mul_one]

end TorusSplitting

end ElemAbelianSchwartz

end SchwartzBruhat
