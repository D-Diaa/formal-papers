/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddClassical
public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddDvr

/-!
# Contravariant Metric and Highest-Weight Theory for $U_q(\mathfrak{so}_{2r+1})$

This file develops the diagonal contravariant Hermitian metric and highest-weight theory for
$U_q(\mathfrak{so}_{2r+1})$ on `SoOddQMod.spinorPow`:

1. Explicit diagonal contravariant metric (`spinorPowMetricExp`) making $E_i^* = F_i$, yielding
   anisotropic Hermitian forms, orthogonal projections, and complete reducibility both classically
   ($s = 1$ over `ℂ`) and generically ($s = X$ over `RatFunc ℂ`).
2. Highest-weight vectors, lowering-sequence generation, multiplicity-1 highest-weight spaces,
   Schur's lemma, and the strict Casimir inequality (`soOddCasimir_lt_of_sub_fSeqWeight`).
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix

/-! ### 1. Contravariant Metric, Orthogonal Projections, and Complete Reducibility -/

section HermitianMetric

/-- Diagonal metric exponent on basis vectors of $S^{\otimes n}$ satisfying
$s^{E(y)} (E_i)_{y, x} = (F_i)_{x, y} s^{E(x)}$. -/
def spinorPowMetricExp (r : ℕ) : (n : ℕ) → (Fin n → Fin r → Bool) → ℤ
  | 0, _ => 0
  | n + 1, x =>
    spinorPowMetricExp r n (fun j ↦ x j.castSucc) -
      soOddWeightDot r ((SoOddQMod.spinorPow r ℤ 1 n).wt (fun j ↦ x j.castSucc))
        (spinorWt r (x (Fin.last n)))

@[simp]
lemma spinorPowMetricExp_zero (r : ℕ) (x : Fin 0 → Fin r → Bool) :
    spinorPowMetricExp r 0 x = 0 := rfl

@[simp]
lemma spinorPowMetricExp_succ (r n : ℕ) (x : Fin (n + 1) → Fin r → Bool) :
    spinorPowMetricExp r (n + 1) x =
      spinorPowMetricExp r n (fun j ↦ x j.castSucc) -
        soOddWeightDot r ((SoOddQMod.spinorPow r ℤ 1 n).wt (fun j ↦ x j.castSucc))
          (spinorWt r (x (Fin.last n))) := rfl

lemma spinorPow_wt_indep (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ)
    (x : Fin n → Fin r → Bool) :
    (SoOddQMod.spinorPow r R s n).wt x = (SoOddQMod.spinorPow r ℤ 1 n).wt x := by
  rw [SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt]

/-- Contravariant adjointness $D E_i = F_i^{\mathsf{T}} D$ for $D = \mathrm{diag}(s^{E(x)})$ on
$S^{\otimes n}$ over any commutative ring `R` and unit `s : Rˣ`. -/
theorem spinorPow_metric_adj (r : ℕ) {R : Type*} [CommRing R] (s : Rˣ) :
    ∀ (n : ℕ) (i : Fin r) (y x : Fin n → Fin r → Bool),
      ((s ^ spinorPowMetricExp r n y : Rˣ) : R) *
          (SoOddQMod.spinorPow r R s n).eOp i y x =
        (SoOddQMod.spinorPow r R s n).fOp i x y *
          ((s ^ spinorPowMetricExp r n x : Rˣ) : R)
  | 0, i, y, x => by
    simp [SoOddQMod.spinorPow_zero_eOp, SoOddQMod.spinorPow_zero_fOp]
  | n + 1, i, y, x => by
    let y' : Fin n → Fin r → Bool := fun j ↦ y j.castSucc
    let x' : Fin n → Fin r → Bool := fun j ↦ x j.castSucc
    let yn : Fin r → Bool := y (Fin.last n)
    let xn : Fin r → Bool := x (Fin.last n)
    rw [SoOddQMod.spinorPow_succ_eOp, SoOddQMod.spinorPow_succ_fOp, mul_add, add_mul]
    have h1 : ((s ^ spinorPowMetricExp r (n + 1) y : Rˣ) : R) *
          ((SoOddQMod.spinorPow r R s n).eOp i y' x' *
            (SoOddQMod.spinor r R s).kOp i yn xn) =
        ((SoOddQMod.spinorPow r R s n).fOp i x' y' *
          (if xn = yn then 1 else 0)) *
          ((s ^ spinorPowMetricExp r (n + 1) x : Rˣ) : R) := by
      rw [SoOddQMod.kOp_apply]
      by_cases hyn : yn = xn
      · simp only [hyn, ↓reduceIte, mul_one, SoOddQMod.spinor_wt]
        by_cases he : (SoOddQMod.spinorPow r R s n).eOp i y' x' = 0
        · have hf0 : (SoOddQMod.spinorPow r R s n).fOp i x' y' = 0 := by
            have hadj := spinorPow_metric_adj r s n i y' x'
            rw [he, mul_zero] at hadj
            have hmul := congrArg (· * ((s ^ (-spinorPowMetricExp r n x') : Rˣ) : R)) hadj.symm
            simpa [mul_assoc, ← Units.val_mul, ← zpow_add] using hmul
          simp [he, hf0]
        · have hwt : (SoOddQMod.spinorPow r ℤ 1 n).wt y' =
              (SoOddQMod.spinorPow r ℤ 1 n).wt x' + soOddSimpleRoot r i := by
            rw [← spinorPow_wt_indep r R s n y', ← spinorPow_wt_indep r R s n x']
            exact (SoOddQMod.spinorPow r R s n).eOp_wt i y' x' he
          have hadj := spinorPow_metric_adj r s n i y' x'
          have hexp : ((s ^ spinorPowMetricExp r (n + 1) y : Rˣ) : R) *
                (((s ^ 2) ^ soOddKExp r i (spinorWt r xn) : Rˣ) : R) =
              ((s ^ spinorPowMetricExp r n y' : Rˣ) : R) *
                ((s ^ (-soOddWeightDot r ((SoOddQMod.spinorPow r ℤ 1 n).wt x')
                  (spinorWt r xn)) : Rˣ) : R) := by
            rw [← Units.val_mul, ← Units.val_mul]
            congr 1
            rw [← zpow_natCast s 2, ← zpow_mul, ← zpow_add, ← zpow_add]
            congr 1
            simp only [spinorPowMetricExp_succ, y', yn, hyn, hwt, soOddWeightDot_add_left,
              soOddWeightDot_simpleRoot]
            push_cast; ring
          have hexp2 : ((s ^ spinorPowMetricExp r (n + 1) x : Rˣ) : R) =
              ((s ^ spinorPowMetricExp r n x' : Rˣ) : R) *
                ((s ^ (-soOddWeightDot r ((SoOddQMod.spinorPow r ℤ 1 n).wt x')
                  (spinorWt r xn)) : Rˣ) : R) := by
            rw [← Units.val_mul]
            congr 1
            rw [← zpow_add, spinorPowMetricExp_succ, sub_eq_add_neg]
          calc ((s ^ spinorPowMetricExp r (n + 1) y : Rˣ) : R) *
                ((SoOddQMod.spinorPow r R s n).eOp i y' x' *
                  (((s ^ 2) ^ soOddKExp r i (spinorWt r xn) : Rˣ) : R))
              = (((s ^ spinorPowMetricExp r (n + 1) y : Rˣ) : R) *
                  (((s ^ 2) ^ soOddKExp r i (spinorWt r xn) : Rˣ) : R)) *
                  (SoOddQMod.spinorPow r R s n).eOp i y' x' := by ring
            _ = ((s ^ spinorPowMetricExp r n y' : Rˣ) : R) *
                  (SoOddQMod.spinorPow r R s n).eOp i y' x' *
                  ((s ^ (-soOddWeightDot r ((SoOddQMod.spinorPow r ℤ 1 n).wt x')
                    (spinorWt r xn)) : Rˣ) : R) := by rw [hexp]; ring
            _ = (SoOddQMod.spinorPow r R s n).fOp i x' y' *
                  ((s ^ spinorPowMetricExp r n x' : Rˣ) : R) *
                  ((s ^ (-soOddWeightDot r ((SoOddQMod.spinorPow r ℤ 1 n).wt x')
                    (spinorWt r xn)) : Rˣ) : R) := by rw [hadj]
            _ = _ := by rw [hexp2]; ring
      · have hxy : xn ≠ yn := Ne.symm hyn
        simp [hyn, hxy]
    have h2 : ((s ^ spinorPowMetricExp r (n + 1) y : Rˣ) : R) *
          ((if y' = x' then 1 else 0) * spinorE r R i yn xn) =
        ((SoOddQMod.spinorPow r R s n).kInvOp i x' y' * spinorF r R i xn yn) *
          ((s ^ spinorPowMetricExp r (n + 1) x : Rˣ) : R) := by
      rw [SoOddQMod.kInvOp_apply]
      by_cases hyx : y' = x'
      · simp only [hyx, ↓reduceIte, one_mul]
        have hfe : spinorF r R i xn yn = spinorE r R i yn xn := by
          have ht := congrArg (fun M : Matrix _ _ R ↦ M xn yn) (spinorF_eq_transpose_spinorE r R i)
          simpa [Matrix.transpose_apply] using ht
        rw [hfe]
        by_cases he : spinorE r R i yn xn = 0
        · simp [he]
        · have hwt : spinorWt r yn = spinorWt r xn + soOddSimpleRoot r i :=
            (SoOddQMod.spinor r R s).eOp_wt i yn xn he
          have hexp : ((s ^ spinorPowMetricExp r (n + 1) y : Rˣ) : R) =
              (((s ^ 2) ^ (-soOddKExp r i ((SoOddQMod.spinorPow r R s n).wt x')) : Rˣ) : R) *
                ((s ^ spinorPowMetricExp r (n + 1) x : Rˣ) : R) := by
            rw [← Units.val_mul]
            congr 1
            rw [← zpow_natCast s 2, ← zpow_mul, ← zpow_add]
            congr 1
            simp only [spinorPowMetricExp_succ, y', x', hyx, yn, xn, hwt,
              spinorPow_wt_indep r R s n, soOddWeightDot_add_right,
              soOddWeightDot_symm _ _ (soOddSimpleRoot r i), soOddWeightDot_simpleRoot]
            push_cast; ring
          rw [hexp]; ring
      · have hxy : x' ≠ y' := Ne.symm hyx
        simp [hyx, hxy]
    rw [h1, h2]

section AbstractHerm

variable {r : ℕ} {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type} [Fintype ι]

/-- Sesquilinear diagonal form $\langle u, v \rangle_{\sigma, d} = \sum_x \sigma(u_x) d_x v_x$. -/
def soOddHermForm (σ : K →+* K) (d : ι → K) (u v : ι → K) : K :=
  ∑ x : ι, σ (u x) * d x * v x

/-- Right orthogonal complement of a `K`-subspace `W` with respect to `soOddHermForm σ d`. -/
def soOddOrthComp (σ : K →+* K) (d : ι → K) (W : Submodule K (ι → K)) :
    Submodule K (ι → K) where
  carrier := {v | ∀ u ∈ W, soOddHermForm σ d u v = 0}
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    have h1 : soOddHermForm σ d u v₁ = 0 := hv₁ u hu
    have h2 : soOddHermForm σ d u v₂ = 0 := hv₂ u hu
    simp only [soOddHermForm] at h1 h2 ⊢
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
  zero_mem' u _ := by simp [soOddHermForm]
  smul_mem' c {v} hv u hu := by
    have hscale : soOddHermForm σ d u (c • v) = c * soOddHermForm σ d u v := by
      simp only [soOddHermForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hscale, hv u hu, mul_zero]

lemma soOddHermForm_add_left (σ : K →+* K) (d : ι → K) (u₁ u₂ v : ι → K) :
    soOddHermForm σ d (u₁ + u₂) v = soOddHermForm σ d u₁ v + soOddHermForm σ d u₂ v := by
  simp only [soOddHermForm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma soOddHermForm_smul_left (σ : K →+* K) (d : ι → K) (c : K) (u v : ι → K) :
    soOddHermForm σ d (c • u) v = σ c * soOddHermForm σ d u v := by
  simp only [soOddHermForm, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

lemma soOddHermForm_symm (σ : K →+* K) (hσ : ∀ a, σ (σ a) = a) (d : ι → K)
    (hd : ∀ x, σ (d x) = d x) (u v : ι → K) :
    σ (soOddHermForm σ d u v) = soOddHermForm σ d v u := by
  simp only [soOddHermForm, map_sum, map_mul, hσ, hd]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

lemma soOddOrthComp_isSoOddSubmod [DecidableEq ι] {M : SoOddQMod r K s ι} (σ : K →+* K)
    (d : ι → K) (heσ : ∀ i y x, σ (M.eOp i y x) = M.eOp i y x)
    (hfσ : ∀ i y x, σ (M.fOp i y x) = M.fOp i y x)
    (hadj : ∀ i y x, d y * M.eOp i y x = M.fOp i x y * d x)
    {W : Submodule K (ι → K)} (hW : IsSoOddSubmod M W) :
    IsSoOddSubmod M (soOddOrthComp σ d W) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv w u hu
    have h1 : soOddHermForm σ d u (soOddWeightProj M w v) =
        soOddHermForm σ d (soOddWeightProj M w u) v := by
      simp only [soOddHermForm, soOddWeightProj_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hwx : M.wt x = w <;> simp [hwx]
    rw [h1]
    exact hv _ (hW.1 u hu w)
  · intro i v hv u hu
    have h1 : soOddHermForm σ d u (M.eOp i *ᵥ v) = soOddHermForm σ d (M.fOp i *ᵥ u) v := by
      simp only [soOddHermForm, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
        map_sum, map_mul, hfσ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have h := hadj i y x
      calc σ (u y) * d y * (M.eOp i y x * v x)
          = σ (u y) * (d y * M.eOp i y x) * v x := by ring
        _ = σ (u y) * (M.fOp i x y * d x) * v x := by rw [h]
        _ = M.fOp i x y * σ (u y) * d x * v x := by ring
    rw [h1]
    exact hv _ (hW.2.2 i u hu)
  · intro i v hv u hu
    have h1 : soOddHermForm σ d u (M.fOp i *ᵥ v) = soOddHermForm σ d (M.eOp i *ᵥ u) v := by
      simp only [soOddHermForm, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
        map_sum, map_mul, heσ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have h := hadj i x y
      calc σ (u y) * d y * (M.fOp i y x * v x)
          = σ (u y) * (M.fOp i y x * d y) * v x := by ring
        _ = σ (u y) * (d x * M.eOp i x y) * v x := by rw [← h]
        _ = M.eOp i x y * σ (u y) * d x * v x := by ring
    rw [h1]
    exact hv _ (hW.2.1 i u hu)

lemma soOddOrthComp_disjoint (σ : K →+* K) (d : ι → K)
    (haniso : ∀ u : ι → K, u ≠ 0 → soOddHermForm σ d u u ≠ 0)
    (W : Submodule K (ι → K)) : Disjoint W (soOddOrthComp σ d W) := by
  rw [Submodule.disjoint_def]
  intro u huW huO
  by_contra hu0
  exact haniso u hu0 (huO u huW)

lemma soOddOrthComp_sup_eq_top (σ : K →+* K) (d : ι → K)
    (haniso : ∀ u : ι → K, u ≠ 0 → soOddHermForm σ d u u ≠ 0)
    (W : Submodule K (ι → K)) : W ⊔ soOddOrthComp σ d W = ⊤ := by
  let b := Module.finBasis K W
  let Φ : (ι → K) →ₗ[K] (Fin (Module.finrank K W) → K) :=
    { toFun := fun v j ↦ soOddHermForm σ d (b j).1 v
      map_add' := fun v₁ v₂ ↦ by
        ext j
        simp only [Pi.add_apply, soOddHermForm, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, soOddHermForm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring }
  have hker : LinearMap.ker Φ = soOddOrthComp σ d W := by
    ext v
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply]
    constructor
    · intro hv u hu
      have hexp : (⟨u, hu⟩ : W) = ∑ j, b.repr ⟨u, hu⟩ j • b j := (b.sum_repr ⟨u, hu⟩).symm
      have hu_eq : u = ∑ j, b.repr ⟨u, hu⟩ j • (b j).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val hexp
      rw [hu_eq]
      have hlin : ∀ (S : Finset (Fin (Module.finrank K W))) (c : Fin (Module.finrank K W) → K),
          soOddHermForm σ d (∑ j ∈ S, c j • (b j).1) v =
            ∑ j ∈ S, σ (c j) * soOddHermForm σ d (b j).1 v := by
        intro S c
        classical
        induction S using Finset.induction_on with
        | empty => simp [soOddHermForm]
        | @insert j S hj ih =>
          rw [Finset.sum_insert hj, soOddHermForm_add_left, soOddHermForm_smul_left, ih,
            Finset.sum_insert hj]
      rw [hlin]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [show soOddHermForm σ d (b j).1 v = 0 from hv j, mul_zero]
    · intro hv j
      exact hv (b j).1 (b j).2
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker] at hrn
  have hle : Module.finrank K (LinearMap.range Φ) ≤ Module.finrank K W := by
    calc Module.finrank K (LinearMap.range Φ)
        ≤ Module.finrank K (Fin (Module.finrank K W) → K) := Submodule.finrank_le _
      _ = Module.finrank K W := by simp
  have hdisj := soOddOrthComp_disjoint σ d haniso W
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (soOddOrthComp σ d W)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  have htop_le : Module.finrank K (ι → K) ≤ Module.finrank K ↥(W ⊔ soOddOrthComp σ d W) := by
    omega
  exact Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le (W ⊔ soOddOrthComp σ d W)) htop_le)

/-- Orthogonal intertwiner projection onto a submodule `W` with respect to an anisotropic
contravariant Hermitian form. -/
theorem soOddSubmod_orthProj [DecidableEq ι] {M : SoOddQMod r K s ι} (σ : K →+* K) (d : ι → K)
    (heσ : ∀ i y x, σ (M.eOp i y x) = M.eOp i y x)
    (hfσ : ∀ i y x, σ (M.fOp i y x) = M.fOp i y x)
    (hadj : ∀ i y x, d y * M.eOp i y x = M.fOp i x y * d x)
    (haniso : ∀ u : ι → K, u ≠ 0 → soOddHermForm σ d u u ≠ 0)
    {W : Submodule K (ι → K)} (hW : IsSoOddSubmod M W) :
    ∃ p : SoOddQHom M M,
      p.comp p = p ∧
      (∀ v, p.toMatrix *ᵥ v ∈ W) ∧
      (∀ v ∈ W, p.toMatrix *ᵥ v = v) ∧
      (∀ v ∈ soOddOrthComp σ d W, p.toMatrix *ᵥ v = 0) := by
  have hW' := soOddOrthComp_isSoOddSubmod σ d heσ hfσ hadj hW
  have hdisj := soOddOrthComp_disjoint σ d haniso W
  have hsup := soOddOrthComp_sup_eq_top σ d haniso W
  have hsplit : ∀ v : ι → K, ∃ u ∈ W, ∃ w ∈ soOddOrthComp σ d W, v = u + w := fun v ↦ by
    have hv : v ∈ W ⊔ soOddOrthComp σ d W := by rw [hsup]; trivial
    obtain ⟨u, hu, w, hw, hEq⟩ := Submodule.mem_sup.mp hv
    exact ⟨u, hu, w, hw, hEq.symm⟩
  have huniq : ∀ {u₁ u₂ w₁ w₂ : ι → K}, u₁ ∈ W → u₂ ∈ W →
      w₁ ∈ soOddOrthComp σ d W → w₂ ∈ soOddOrthComp σ d W →
      u₁ + w₁ = u₂ + w₂ → u₁ = u₂ := by
    intro u₁ u₂ w₁ w₂ hu₁ hu₂ hw₁ hw₂ hEq
    have hdiff : u₁ - u₂ = w₂ - w₁ := by
      have := congrArg (fun z ↦ z - u₂ - w₁) hEq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hmemW : u₁ - u₂ ∈ W := W.sub_mem hu₁ hu₂
    have hmemO : u₁ - u₂ ∈ soOddOrthComp σ d W := by
      rw [hdiff]; exact (soOddOrthComp σ d W).sub_mem hw₂ hw₁
    have h0 : u₁ - u₂ = 0 := Submodule.disjoint_def.mp hdisj (u₁ - u₂) hmemW hmemO
    exact sub_eq_zero.mp h0
  let proj : (ι → K) → (ι → K) := fun v ↦ (hsplit v).choose
  have hproj_mem : ∀ v, proj v ∈ W := fun v ↦ (hsplit v).choose_spec.1
  have hproj_orth : ∀ v, v - proj v ∈ soOddOrthComp σ d W := fun v ↦ by
    obtain ⟨w, hw, hv⟩ := (hsplit v).choose_spec.2
    have hEq : v - proj v = w :=
      (congrArg (· - proj v) hv).trans (add_sub_cancel_left (proj v) w)
    rwa [hEq]
  have hproj_eq : ∀ {v u : ι → K}, u ∈ W → v - u ∈ soOddOrthComp σ d W → proj v = u :=
    fun {v u} hu hvu ↦ huniq (hproj_mem v) hu (hproj_orth v) hvu (by abel)
  have hproj_add : ∀ v₁ v₂, proj (v₁ + v₂) = proj v₁ + proj v₂ := fun v₁ v₂ ↦ by
    refine hproj_eq (W.add_mem (hproj_mem v₁) (hproj_mem v₂)) ?_
    have hEq : v₁ + v₂ - (proj v₁ + proj v₂) = (v₁ - proj v₁) + (v₂ - proj v₂) := by abel
    rw [hEq]
    exact (soOddOrthComp σ d W).add_mem (hproj_orth v₁) (hproj_orth v₂)
  have hproj_smul : ∀ c v, proj (c • v) = c • proj v := fun c v ↦ by
    refine hproj_eq (W.smul_mem c (hproj_mem v)) ?_
    have hEq : c • v - c • proj v = c • (v - proj v) := (smul_sub c v (proj v)).symm
    rw [hEq]
    exact (soOddOrthComp σ d W).smul_mem c (hproj_orth v)
  let P : Matrix ι ι K := Matrix.of fun y x ↦ proj (Pi.single x (1 : K)) y
  have hP_mulVec : ∀ v, P *ᵥ v = proj v := fun v ↦ by
    have hv_sum : v = ∑ x : ι, v x • Pi.single x (1 : K) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    have hproj_sum : ∀ S : Finset ι,
        proj (∑ x ∈ S, v x • Pi.single x (1 : K)) = ∑ x ∈ S, v x • proj (Pi.single x (1 : K)) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        simpa using hproj_eq W.zero_mem (by simp)
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, hproj_add, hproj_smul, ih, Finset.sum_insert ha]
    ext y
    conv_rhs => rw [hv_sum, hproj_sum]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hcomm_wt : ∀ w v, proj (soOddWeightProj M w v) = soOddWeightProj M w (proj v) := fun w v ↦ by
    refine hproj_eq (hW.1 _ (hproj_mem v) w) ?_
    have hEq : soOddWeightProj M w v - soOddWeightProj M w (proj v) =
        soOddWeightProj M w (v - proj v) := (map_sub _ _ _).symm
    rw [hEq]
    exact hW'.1 _ (hproj_orth v) w
  have hcomm_e : ∀ i v, proj (M.eOp i *ᵥ v) = M.eOp i *ᵥ proj v := fun i v ↦ by
    refine hproj_eq (hW.2.1 i _ (hproj_mem v)) ?_
    have hEq : M.eOp i *ᵥ v - M.eOp i *ᵥ proj v = M.eOp i *ᵥ (v - proj v) :=
      (Matrix.mulVec_sub _ _ _).symm
    rw [hEq]
    exact hW'.2.1 i _ (hproj_orth v)
  have hcomm_f : ∀ i v, proj (M.fOp i *ᵥ v) = M.fOp i *ᵥ proj v := fun i v ↦ by
    refine hproj_eq (hW.2.2 i _ (hproj_mem v)) ?_
    have hEq : M.fOp i *ᵥ v - M.fOp i *ᵥ proj v = M.fOp i *ᵥ (v - proj v) :=
      (Matrix.mulVec_sub _ _ _).symm
    rw [hEq]
    exact hW'.2.2 i _ (hproj_orth v)
  let p : SoOddQHom M M :=
    { toMatrix := P
      wt_eq := fun y x hne ↦ by
        have h1 : soOddWeightProj M (M.wt x) (Pi.single x (1 : K)) = Pi.single x (1 : K) := by
          ext z; rw [soOddWeightProj_apply, Pi.single_apply]; by_cases hz : z = x <;> simp [hz]
        have h2 := congrFun (hcomm_wt (M.wt x) (Pi.single x (1 : K))) y
        rw [h1, soOddWeightProj_apply] at h2
        by_contra hwt
        have hyx : M.wt y ≠ M.wt x := hwt
        simp only [hyx, ↓reduceIte] at h2
        exact hne h2
      comm_e := fun i ↦ by
        ext y x
        have h1 := congrFun (hcomm_e i (Pi.single x (1 : K))) y
        rw [← hP_mulVec, ← hP_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
        simpa [Matrix.mulVec_single] using h1
      comm_f := fun i ↦ by
        ext y x
        have h1 := congrFun (hcomm_f i (Pi.single x (1 : K))) y
        rw [← hP_mulVec, ← hP_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
        simpa [Matrix.mulVec_single] using h1 }
  refine ⟨p, ?_, fun v ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · ext y x
    have h1 : P *ᵥ (P *ᵥ Pi.single x (1 : K)) = P *ᵥ Pi.single x (1 : K) := by
      rw [hP_mulVec, hP_mulVec]
      exact hproj_eq (hproj_mem _) (by simp)
    rw [Matrix.mulVec_mulVec] at h1
    simpa [p, SoOddQHom.comp_toMatrix, Matrix.mulVec_single] using congrFun h1 y
  · rw [show p.toMatrix = P from rfl, hP_mulVec]; exact hproj_mem v
  · rw [show p.toMatrix = P from rfl, hP_mulVec]; exact hproj_eq hv (by simp)
  · rw [show p.toMatrix = P from rfl, hP_mulVec]
    exact hproj_eq W.zero_mem (by simpa using hv)

/-- Pairwise orthogonal `soOddHermForm`-submodules over an anisotropic form are independent. -/
lemma iSupIndep_of_pairwise_orth {m : ℕ} (σ : K →+* K) (d : ι → K)
    (haniso : ∀ u : ι → K, u ≠ 0 → soOddHermForm σ d u u ≠ 0)
    (U : Fin m → Submodule K (ι → K))
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ∀ u ∈ U j₁, ∀ v ∈ U j₂, soOddHermForm σ d u v = 0) :
    iSupIndep U := by
  rw [iSupIndep_def]
  intro j
  rw [Submodule.disjoint_def]
  intro x hxU hxSup
  have hzero : soOddHermForm σ d x x = 0 := by
    have hker : (⨆ k ≠ j, U k) ≤ soOddOrthComp σ d (U j) := by
      rw [iSup₂_le_iff]
      intro k hk v hv u hu
      exact horth j k hk.symm u hu v hv
    exact hker hxSup x hxU
  by_contra hx0
  exact haniso x hx0 hzero

/-- Complete reducibility into pairwise orthogonal irreducible submodules under an anisotropic
contravariant Hermitian form. -/
theorem soOddSubmod_exists_irred_decomp [DecidableEq ι] {M : SoOddQMod r K s ι} (σ : K →+* K)
    (d : ι → K) (heσ : ∀ i y x, σ (M.eOp i y x) = M.eOp i y x)
    (hfσ : ∀ i y x, σ (M.fOp i y x) = M.fOp i y x)
    (hadj : ∀ i y x, d y * M.eOp i y x = M.fOp i x y * d x)
    (hσ : ∀ a, σ (σ a) = a) (hd : ∀ x, σ (d x) = d x)
    (haniso : ∀ u : ι → K, u ≠ 0 → soOddHermForm σ d u u ≠ 0)
    (W : Submodule K (ι → K)) (hW : IsSoOddSubmod M W) :
    ∃ (m : ℕ) (U : Fin m → Submodule K (ι → K)),
      (∀ j, IsSoOddIrredSubmod M (U j)) ∧
      (⨆ j, U j) = W ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ u ∈ U j₁, ∀ v ∈ U j₂, soOddHermForm σ d u v = 0) ∧
      iSupIndep U := by
  suffices h : ∀ n : ℕ, ∀ W : Submodule K (ι → K), Module.finrank K W ≤ n → IsSoOddSubmod M W →
      ∃ (m : ℕ) (U : Fin m → Submodule K (ι → K)),
        (∀ j, IsSoOddIrredSubmod M (U j)) ∧ (⨆ j, U j) = W ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ u ∈ U j₁, ∀ v ∈ U j₂, soOddHermForm σ d u v = 0) ∧
        iSupIndep U from h (Module.finrank K W) W le_rfl hW
  intro n
  induction n with
  | zero =>
    intro W hfin _
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hfin)
    refine ⟨0, Fin.elim0, fun j ↦ j.elim0, ?_, fun j ↦ j.elim0, ?_⟩
    · rw [hbot]; simp
    · exact iSupIndep_of_pairwise_orth σ d haniso Fin.elim0 fun j ↦ j.elim0
  | succ n ih =>
    intro W hfin hW
    by_cases hbot : W = ⊥
    · refine ⟨0, Fin.elim0, fun j ↦ j.elim0, ?_, fun j ↦ j.elim0, ?_⟩
      · rw [hbot]; simp
      · exact iSupIndep_of_pairwise_orth σ d haniso Fin.elim0 fun j ↦ j.elim0
    · by_cases hirr : IsSoOddIrredSubmod M W
      · refine ⟨1, fun _ ↦ W, fun _ ↦ hirr, by simp,
          fun j₁ j₂ hne ↦ (hne (Subsingleton.elim _ _)).elim,
          ?_⟩
        exact iSupIndep_of_pairwise_orth σ d haniso (fun _ ↦ W)
          fun j₁ j₂ hne ↦ (hne (Subsingleton.elim _ _)).elim
      · have hnot : ¬ ∀ U, IsSoOddSubmod M U → U ≤ W → U = ⊥ ∨ U = W :=
          fun h ↦ hirr ⟨hW, hbot, h⟩
        push Not at hnot
        obtain ⟨U₁, hU₁_sub, hU₁_le, hU₁_bot, hU₁_neW⟩ := hnot
        let U₂ : Submodule K (ι → K) := W ⊓ soOddOrthComp σ d U₁
        have hU₂_sub : IsSoOddSubmod M U₂ := by
          have hO := soOddOrthComp_isSoOddSubmod σ d heσ hfσ hadj hU₁_sub
          exact ⟨fun v hv w ↦ ⟨hW.1 v hv.1 w, hO.1 v hv.2 w⟩,
            fun i v hv ↦ ⟨hW.2.1 i v hv.1, hO.2.1 i v hv.2⟩,
            fun i v hv ↦ ⟨hW.2.2 i v hv.1, hO.2.2 i v hv.2⟩⟩
        have hsup : U₁ ⊔ U₂ = W := by
          apply le_antisymm (sup_le hU₁_le inf_le_left)
          intro w hw
          have hmem : w ∈ U₁ ⊔ soOddOrthComp σ d U₁ := by
            rw [soOddOrthComp_sup_eq_top σ d haniso U₁]; trivial
          obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hmem
          have hvW : v ∈ W := by
            have := W.sub_mem hw (hU₁_le hu)
            simpa using this
          exact Submodule.mem_sup.mpr ⟨u, hu, v, ⟨hvW, hv⟩, rfl⟩
        have hdisj : Disjoint U₁ U₂ :=
          (soOddOrthComp_disjoint σ d haniso U₁).mono_right inf_le_right
        have hsum_fin := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
        rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hsum_fin
        have hfin₁_pos : 0 < Module.finrank K U₁ :=
          Nat.pos_of_ne_zero fun h0 ↦ hU₁_bot (Submodule.finrank_eq_zero.mp h0)
        have hfin₂_pos : 0 < Module.finrank K U₂ := by
          refine Nat.pos_of_ne_zero fun h0 ↦ hU₁_neW ?_
          have hU₂_bot : U₂ = ⊥ := Submodule.finrank_eq_zero.mp h0
          simpa [hU₂_bot] using hsup
        obtain ⟨m₁, F₁, hF₁_irr, hF₁_sup, hF₁_orth, _⟩ := ih U₁ (by omega) hU₁_sub
        obtain ⟨m₂, F₂, hF₂_irr, hF₂_sup, hF₂_orth, _⟩ := ih U₂ (by omega) hU₂_sub
        let F : Fin (m₁ + m₂) → Submodule K (ι → K) := Fin.append F₁ F₂
        have hF_irr : ∀ j, IsSoOddIrredSubmod M (F j) := fun j ↦
          Fin.addCases (fun a ↦ by simpa [F] using hF₁_irr a)
            (fun b ↦ by simpa [F] using hF₂_irr b) j
        have hF_sup : (⨆ j, F j) = W := by
          rw [← hsup, ← hF₁_sup, ← hF₂_sup]
          apply le_antisymm
          · refine iSup_le fun j ↦ Fin.addCases
              (fun a ↦ by simpa [F] using le_trans (le_iSup F₁ a) le_sup_left)
              (fun b ↦ by simpa [F] using le_trans (le_iSup F₂ b) le_sup_right) j
          · refine sup_le (iSup_le fun a ↦ ?_) (iSup_le fun b ↦ ?_)
            · simpa [F] using le_iSup F (Fin.castAdd m₂ a)
            · simpa [F] using le_iSup F (Fin.natAdd m₁ b)
        have hF_orth : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ u ∈ F j₁, ∀ v ∈ F j₂, soOddHermForm σ d u v = 0 := by
          intro j₁ j₂ hne u hu v hv
          refine Fin.addCases (motive := fun j₁ ↦ j₁ ≠ j₂ → u ∈ F j₁ → _)
            (fun a₁ hne' hu' ↦
              Fin.addCases (motive := fun j₂ ↦ Fin.castAdd m₂ a₁ ≠ j₂ → v ∈ F j₂ → _)
              (fun a₂ hne'' hv' ↦ hF₁_orth a₁ a₂ (fun h ↦ hne'' (by rw [h])) u
                (by simpa [F] using hu') v (by simpa [F] using hv'))
              (fun b₂ _ hv' ↦ by
                have hu1 : u ∈ U₁ := by rw [← hF₁_sup]; exact le_iSup F₁ a₁ (by simpa [F] using hu')
                have hv2 : v ∈ U₂ := by rw [← hF₂_sup]; exact le_iSup F₂ b₂ (by simpa [F] using hv')
                exact hv2.2 u hu1) j₂ hne' hv)
            (fun b₁ hne' hu' ↦
              Fin.addCases (motive := fun j₂ ↦ Fin.natAdd m₁ b₁ ≠ j₂ → v ∈ F j₂ → _)
              (fun a₂ _ hv' ↦ by
                have hu2 : u ∈ U₂ := by rw [← hF₂_sup]; exact le_iSup F₂ b₁ (by simpa [F] using hu')
                have hv1 : v ∈ U₁ := by rw [← hF₁_sup]; exact le_iSup F₁ a₂ (by simpa [F] using hv')
                have h0 := hu2.2 v hv1
                have hsym := soOddHermForm_symm σ hσ d hd v u
                rw [h0, map_zero] at hsym
                exact hsym.symm)
              (fun b₂ hne'' hv' ↦ hF₂_orth b₁ b₂ (fun h ↦ hne'' (by rw [h])) u
                (by simpa [F] using hu') v (by simpa [F] using hv')) j₂ hne' hv) j₁ hne hu
        exact ⟨m₁ + m₂, F, hF_irr, hF_sup, hF_orth, iSupIndep_of_pairwise_orth σ d haniso F hF_orth⟩

/-- Formal character is additive over independent families of `SoOddQMod`-submodules. -/
theorem soOddSubmodChar_iSup_of_indep [DecidableEq ι] {M : SoOddQMod r K s ι} {m : ℕ}
    (U : Fin m → Submodule K (ι → K)) (hU : ∀ j, IsSoOddSubmod M (U j))
    (hind : iSupIndep U) :
    soOddSubmodChar M (⨆ j, U j) = ∑ j : Fin m, soOddSubmodChar M (U j) := by
  ext w
  rw [coeff_soOddSubmodChar, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_soOddSubmodChar]
  have hws : soOddWeightSubspace M (⨆ j, U j) w = ⨆ j, soOddWeightSubspace M (U j) w := by
    apply le_antisymm
    · intro v ⟨hvSup, hvWt⟩
      have hproj_eq : soOddWeightProj M w v = v := by
        ext x; rw [soOddWeightProj_apply]; by_cases hx : M.wt x = w
        · simp [hx]
        · simp [hx, hvWt x hx]
      rw [← hproj_eq]
      refine Submodule.iSup_induction
        (motive := fun z ↦ soOddWeightProj M w z ∈ ⨆ j, soOddWeightSubspace M (U j) w)
        _ hvSup
        (fun j u hu ↦ le_iSup (fun k ↦ soOddWeightSubspace M (U k) w) j
          (soOddWeightProj_mem_weightSubspace (hU j) hu w))
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun u₁ u₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    · refine iSup_le fun j v ⟨hvU, hvWt⟩ ↦ ⟨le_iSup U j hvU, hvWt⟩
  have hind_ws : iSupIndep (fun j ↦ soOddWeightSubspace M (U j) w) := by
    rw [iSupIndep_def] at hind ⊢
    intro j
    refine (hind j).mono (fun _ hv ↦ hv.1) (iSup₂_le fun k hk ↦ le_trans (fun _ hv ↦ hv.1)
      (le_iSup₂ (f := fun k (_ : k ≠ j) ↦ U k) k hk))
  have hfin_iSup : ∀ (S : Finset (Fin m)),
      Module.finrank K (⨆ j ∈ S, soOddWeightSubspace M (U j) w : Submodule K (ι → K)) =
        ∑ j ∈ S, Module.finrank K (soOddWeightSubspace M (U j) w) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, ← ih]
      have hsup_eq : (⨆ j ∈ insert a S, soOddWeightSubspace M (U j) w : Submodule K (ι → K)) =
          soOddWeightSubspace M (U a) w ⊔ ⨆ j ∈ S, soOddWeightSubspace M (U j) w := by
        simp [iSup_or, iSup_sup_eq]
      rw [hsup_eq]
      have hdisj : Disjoint (soOddWeightSubspace M (U a) w)
          (⨆ j ∈ S, soOddWeightSubspace M (U j) w) := by
        refine (iSupIndep_def.mp hind_ws a).mono_right ?_
        refine iSup₂_le fun b hb ↦ le_iSup₂ (f := fun k (_ : k ≠ a) ↦
          soOddWeightSubspace M (U k) w) b (fun hba ↦ ha (hba ▸ hb))
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (soOddWeightSubspace M (U a) w) (⨆ j ∈ S, soOddWeightSubspace M (U j) w)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
      exact hadd
  have huniv : (⨆ j : Fin m, soOddWeightSubspace M (U j) w) =
      ⨆ j ∈ (Finset.univ : Finset (Fin m)), soOddWeightSubspace M (U j) w := by simp
  rw [hws, huniv, hfin_iSup Finset.univ, Nat.cast_sum]

end AbstractHerm

private lemma spinorPow_map_eOp {R : Type*} [CommRing R] (f : R →+* R) {s : Rˣ}
    (hs : Units.map f.toMonoidHom s = s) (r n : ℕ) (i : Fin r) (y x : Fin n → Fin r → Bool) :
    f ((SoOddQMod.spinorPow r R s n).eOp i y x) = (SoOddQMod.spinorPow r R s n).eOp i y x := by
  have h := congrArg (fun M : SoOddQMod r R _ _ ↦ M.eOp i y x) (spinorPow_baseChange_eq r f s n)
  change f ((SoOddQMod.spinorPow r R s n).eOp i y x) =
    (SoOddQMod.spinorPow r R (Units.map f.toMonoidHom s) n).eOp i y x at h
  rw [hs] at h
  exact h

private lemma spinorPow_map_fOp {R : Type*} [CommRing R] (f : R →+* R) {s : Rˣ}
    (hs : Units.map f.toMonoidHom s = s) (r n : ℕ) (i : Fin r) (y x : Fin n → Fin r → Bool) :
    f ((SoOddQMod.spinorPow r R s n).fOp i y x) = (SoOddQMod.spinorPow r R s n).fOp i y x := by
  have h := congrArg (fun M : SoOddQMod r R _ _ ↦ M.fOp i y x) (spinorPow_baseChange_eq r f s n)
  change f ((SoOddQMod.spinorPow r R s n).fOp i y x) =
    (SoOddQMod.spinorPow r R (Units.map f.toMonoidHom s) n).fOp i y x at h
  rw [hs] at h
  exact h

/-- The standard Hermitian form on $S^{\otimes n}_1$ over `ℂ` is anisotropic. -/
lemma classical_herm_aniso (r n : ℕ) (u : (Fin n → Fin r → Bool) → ℂ) (hu : u ≠ 0) :
    soOddHermForm (starRingEnd ℂ) (fun _ ↦ (1 : ℂ)) u u ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, u x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  intro h0
  have hre : (soOddHermForm (starRingEnd ℂ) (fun _ ↦ (1 : ℂ)) u u).re = 0 := by
    rw [h0]; simp
  have hsum : (soOddHermForm (starRingEnd ℂ) (fun _ ↦ (1 : ℂ)) u u).re =
      ∑ x, Complex.normSq (u x) := by
    simp only [soOddHermForm, mul_one, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [hsum] at hre
  have hpos : 0 < ∑ x, Complex.normSq (u x) :=
    Finset.sum_pos' (fun x _ ↦ Complex.normSq_nonneg (u x))
      ⟨x₀, Finset.mem_univ x₀, Complex.normSq_pos.mpr hx₀⟩
  linarith

/-- The contravariant Hermitian form on $S^{\otimes n}_X$ over `RatFunc ℂ` is anisotropic. -/
lemma generic_herm_aniso (r n : ℕ) (u : (Fin n → Fin r → Bool) → RatFunc ℂ) (hu : u ≠ 0) :
    soOddHermForm soOddRatFuncConj
      (fun x ↦ ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ))
      u u ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, u x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  have hnum₀ : (u x₀).num ≠ 0 := fun h0 ↦
    hx₀ (by rw [← RatFunc.num_div_denom (u x₀), h0, map_zero, zero_div])
  let P : Polynomial ℂ := (u x₀).num * ∏ x : Fin n → Fin r → Bool, (u x).denom
  have hP0 : P ≠ 0 :=
    mul_ne_zero hnum₀ (Finset.prod_ne_zero_iff.mpr fun x _ ↦ RatFunc.denom_ne_zero (u x))
  have hex_nat : ∃ k : ℕ, P.eval (((k + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    classical
    let S : Finset ℂ := P.roots.toFinset
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) : ℂ)) := by
      intro a b hab
      have hnat : ((a + 1 : ℕ) : ℂ) = ((b + 1 : ℕ) : ℂ) := by simpa using hab
      have := Nat.cast_injective (R := ℂ) hnat
      omega
    have hsub : Set.range (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) : ℂ)) ⊆ (S : Set ℂ) := by
      rintro _ ⟨k, rfl⟩
      simp only [S, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0,
        Polynomial.IsRoot.def]
      exact h k
    exact (Set.infinite_range_of_injective hinj) (S.finite_toSet.subset hsub)
  obtain ⟨k, hkP⟩ := hex_nat
  let t : ℝ := (k + 1 : ℕ)
  have hkP' : P.eval (t : ℂ) ≠ 0 := hkP
  have ht_pos : 0 < t := by positivity
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hnum₀_ev : (u x₀).num.eval (t : ℂ) ≠ 0 := fun h0 ↦
    hkP' (by simp only [P, Polynomial.eval_mul, h0, zero_mul])
  have hden_ev : ∀ x, (u x).denom.eval (t : ℂ) ≠ 0 := fun x h0 ↦ by
    apply hkP'
    simp only [P, Polynomial.eval_mul, Polynomial.eval_prod]
    have hprod0 : (∏ y, (u y).denom.eval (t : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) h0
    rw [hprod0, mul_zero]
  have hu_reg : ∀ x, u x ∈ SoOddRegAt (t : ℂ) := fun x ↦
    (mem_soOddRegAt_iff_denom_eval_ne_zero (t : ℂ) (u x)).mpr (hden_ev x)
  have hd_reg : ∀ x, ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈
      SoOddRegAt (t : ℂ) := fun x ↦ by
    have h1 : (((soOddRegXUnit (t : ℂ) ht_ne ^ spinorPowMetricExp r n x : (SoOddRegAt (t : ℂ))ˣ) :
        SoOddRegAt (t : ℂ)) : RatFunc ℂ) =
        ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
      have hm := soOddRegXUnit_map_subtype (t : ℂ) ht_ne
      change ((Units.map (SoOddRegAt (t : ℂ)).val.toRingHom.toMonoidHom
        (soOddRegXUnit (t : ℂ) ht_ne ^ spinorPowMetricExp r n x) : (RatFunc ℂ)ˣ) : RatFunc ℂ) = _
      rw [map_zpow, hm]
    rw [← h1]
    exact ((soOddRegXUnit (t : ℂ) ht_ne ^ spinorPowMetricExp r n x : (SoOddRegAt (t : ℂ))ˣ) :
      SoOddRegAt (t : ℂ)).2
  have hterm_reg : ∀ x,
      ∃ hreg : soOddRatFuncConj (u x) *
          ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ) * u x ∈
          SoOddRegAt (t : ℂ),
        soOddEvAt (t : ℂ) ⟨_, hreg⟩ =
          ((Complex.normSq (soOddEvAt (t : ℂ) ⟨u x, hu_reg x⟩) *
            t ^ spinorPowMetricExp r n x : ℝ) : ℂ) := fun x ↦ by
    obtain ⟨hc_reg, hc_ev⟩ := soOddEvAt_conj_real t ⟨u x, hu_reg x⟩
    refine ⟨(SoOddRegAt (t : ℂ)).mul_mem ((SoOddRegAt (t : ℂ)).mul_mem hc_reg (hd_reg x))
      (hu_reg x), ?_⟩
    have hmul : (⟨soOddRatFuncConj (u x) *
        ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ) * u x,
        (SoOddRegAt (t : ℂ)).mul_mem ((SoOddRegAt (t : ℂ)).mul_mem hc_reg (hd_reg x))
          (hu_reg x)⟩ : SoOddRegAt (t : ℂ)) =
        ⟨soOddRatFuncConj (u x), hc_reg⟩ *
          ⟨((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ),
            hd_reg x⟩ *
          ⟨u x, hu_reg x⟩ := Subtype.ext rfl
    have hd_ev : soOddEvAt (t : ℂ)
        ⟨((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ), hd_reg x⟩ =
        ((t ^ spinorPowMetricExp r n x : ℝ) : ℂ) := by
      have heq : (⟨((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ),
          hd_reg x⟩ : SoOddRegAt (t : ℂ)) =
          ((soOddRegXUnit (t : ℂ) ht_ne ^ spinorPowMetricExp r n x : (SoOddRegAt (t : ℂ))ˣ) :
            SoOddRegAt (t : ℂ)) := by
        apply Subtype.ext
        change _ = ((Units.map (SoOddRegAt (t : ℂ)).val.toRingHom.toMonoidHom
          (soOddRegXUnit (t : ℂ) ht_ne ^ spinorPowMetricExp r n x) : (RatFunc ℂ)ˣ) : RatFunc ℂ)
        rw [map_zpow, soOddRegXUnit_map_subtype]
      rw [heq]
      change ((Units.map (soOddEvAt (t : ℂ)).toRingHom.toMonoidHom
        (soOddRegXUnit (t : ℂ) ht_ne ^ spinorPowMetricExp r n x) : ℂˣ) : ℂ) = _
      rw [map_zpow, soOddRegXUnit_map_evAt]
      simp [Complex.ofReal_zpow]
    rw [hmul, map_mul, map_mul, hc_ev, hd_ev, Complex.ofReal_mul]
    rw [mul_comm (star (soOddEvAt (t : ℂ) ⟨u x, hu_reg x⟩)), mul_assoc,
      mul_comm (star (soOddEvAt (t : ℂ) ⟨u x, hu_reg x⟩)),
      Complex.star_def, Complex.mul_conj, mul_comm]
  intro h0
  have hsum_reg : soOddHermForm soOddRatFuncConj
      (fun x ↦ ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ))
      u u ∈ SoOddRegAt (t : ℂ) :=
    (SoOddRegAt (t : ℂ)).sum_mem fun x _ ↦ (hterm_reg x).1
  have hev0 : soOddEvAt (t : ℂ) ⟨_, hsum_reg⟩ = 0 := by
    have : (⟨soOddHermForm soOddRatFuncConj
        (fun x ↦ ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ))
        u u, hsum_reg⟩ : SoOddRegAt (t : ℂ)) = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hev_sum : soOddEvAt (t : ℂ) ⟨_, hsum_reg⟩ =
      ∑ x, ((Complex.normSq (soOddEvAt (t : ℂ) ⟨u x, hu_reg x⟩) *
        t ^ spinorPowMetricExp r n x : ℝ) : ℂ) := by
    have hEq : (⟨soOddHermForm soOddRatFuncConj
        (fun x ↦ ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ))
        u u, hsum_reg⟩ : SoOddRegAt (t : ℂ)) =
        ∑ x, (⟨_, (hterm_reg x).1⟩ : SoOddRegAt (t : ℂ)) := by
      apply Subtype.ext; simp [soOddHermForm]
    rw [hEq, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ (hterm_reg x).2
  have hre : (∑ x, Complex.normSq (soOddEvAt (t : ℂ) ⟨u x, hu_reg x⟩) *
      t ^ spinorPowMetricExp r n x) = 0 := by
    have h1 := congrArg Complex.re (hev_sum.symm.trans hev0)
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at h1
    exact h1
  have hu₀_ev : soOddEvAt (t : ℂ) ⟨u x₀, hu_reg x₀⟩ ≠ 0 := by
    change (u x₀).num.eval (t : ℂ) / (u x₀).denom.eval (t : ℂ) ≠ 0
    exact div_ne_zero hnum₀_ev (hden_ev x₀)
  have hpos : 0 < ∑ x, Complex.normSq (soOddEvAt (t : ℂ) ⟨u x, hu_reg x⟩) *
      t ^ spinorPowMetricExp r n x :=
    Finset.sum_pos'
      (fun x _ ↦ mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg ht_pos.le _))
      ⟨x₀, Finset.mem_univ x₀,
        mul_pos (Complex.normSq_pos.mpr hu₀_ev) (zpow_pos ht_pos _)⟩
  linarith

/-- Complete reducibility of any classical ($s = 1$) submodule of $S^{\otimes n}_1$. -/
theorem classical_exists_irred_decomp (r n : ℕ)
    (W : Submodule ℂ ((Fin n → Fin r → Bool) → ℂ))
    (hW : IsSoOddSubmod (SoOddQMod.spinorPow r ℂ 1 n) W) :
    ∃ (m : ℕ) (U : Fin m → Submodule ℂ ((Fin n → Fin r → Bool) → ℂ)),
      (∀ j, IsSoOddIrredSubmod (SoOddQMod.spinorPow r ℂ 1 n) (U j)) ∧
      (⨆ j, U j) = W ∧ iSupIndep U := by
  obtain ⟨m, U, hirr, hsup, _, hind⟩ := soOddSubmod_exists_irred_decomp
    (M := SoOddQMod.spinorPow r ℂ 1 n) (starRingEnd ℂ) (fun _ ↦ 1)
    (spinorPow_map_eOp (starRingEnd ℂ) (map_one _) r n)
    (spinorPow_map_fOp (starRingEnd ℂ) (map_one _) r n)
    (fun i y x ↦ by simpa using spinorPow_metric_adj r (1 : ℂˣ) n i y x)
    star_star (fun _ ↦ map_one _) (classical_herm_aniso r n) W hW
  exact ⟨m, U, hirr, hsup, hind⟩

/-- Complete reducibility of any generic ($s = X$) submodule of $S^{\otimes n}_X$ into pairwise
orthogonal irreducibles. -/
theorem generic_exists_irred_decomp (r n : ℕ)
    (V : Submodule (RatFunc ℂ) ((Fin n → Fin r → Bool) → RatFunc ℂ))
    (hV : IsSoOddSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) V) :
    ∃ (m : ℕ) (U : Fin m → Submodule (RatFunc ℂ) ((Fin n → Fin r → Bool) → RatFunc ℂ)),
      (∀ j, IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) (U j)) ∧
      (⨆ j, U j) = V ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ u ∈ U j₁, ∀ v ∈ U j₂,
        soOddHermForm soOddRatFuncConj
          (fun x ↦ ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ))
          u v = 0) ∧
      iSupIndep U :=
  soOddSubmod_exists_irred_decomp
    (M := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) soOddRatFuncConj
    (fun x ↦ ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ))
    (spinorPow_map_eOp soOddRatFuncConj (s := soOddRatFuncXUnit) (Units.ext soOddRatFuncConj_X) r n)
    (spinorPow_map_fOp soOddRatFuncConj (s := soOddRatFuncXUnit) (Units.ext soOddRatFuncConj_X) r n)
    (spinorPow_metric_adj r soOddRatFuncXUnit n)
    soOddRatFuncConj_involutive (fun _ ↦ soOddRatFuncConj_XUnit_zpow _)
    (generic_herm_aniso r n) V hV

/-- Existence of an orthogonal intertwiner projector onto any generic submodule of
$S^{\otimes n}_X$. -/
theorem generic_exists_orthProj (r n : ℕ)
    (V : Submodule (RatFunc ℂ) ((Fin n → Fin r → Bool) → RatFunc ℂ))
    (hV : IsSoOddSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) V) :
    ∃ p : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n)
        (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n),
      p.comp p = p ∧
      (∀ v, p.toMatrix *ᵥ v ∈ V) ∧
      (∀ v ∈ V, p.toMatrix *ᵥ v = v) ∧
      (∀ v ∈ soOddOrthComp soOddRatFuncConj
        (fun x ↦ ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ)) V,
        p.toMatrix *ᵥ v = 0) :=
  soOddSubmod_orthProj
    (M := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) soOddRatFuncConj
    (fun x ↦ ((soOddRatFuncXUnit ^ spinorPowMetricExp r n x : (RatFunc ℂ)ˣ) : RatFunc ℂ))
    (spinorPow_map_eOp soOddRatFuncConj (s := soOddRatFuncXUnit) (Units.ext soOddRatFuncConj_X) r n)
    (spinorPow_map_fOp soOddRatFuncConj (s := soOddRatFuncXUnit) (Units.ext soOddRatFuncConj_X) r n)
    (spinorPow_metric_adj r soOddRatFuncXUnit n) (generic_herm_aniso r n) hV

end HermitianMetric

/-! ### 2. Highest-Weight Vectors, Lowering Sequences, Schur's Lemma, and Casimir -/

section HighestWeightTheory

variable {r : ℕ} {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma soOddRhoLevel_simpleRoot_pos (i : Fin r) :
    0 < soOddRhoLevel r (soOddSimpleRoot r i) := by
  change 0 < soOddWeightDot r (soOddTwoRho r) (soOddSimpleRoot r i)
  rw [soOddWeightDot_twoRho_simpleRoot]
  split_ifs <;> omega

/-- Every nonzero submodule of a `SoOddQMod` contains a nonzero highest-weight vector. -/
theorem exists_soOddHW_of_ne_bot {M : SoOddQMod r K s ι} {W : Submodule K (ι → K)}
    (hW : IsSoOddSubmod M W) (hbot : W ≠ ⊥) :
    ∃ (w : Fin r → ℤ) (v : ι → K), v ∈ W ∧ v ≠ 0 ∧ IsSoOddHW M w v := by
  classical
  let S : Finset (Fin r → ℤ) :=
    (Finset.univ.image M.wt).filter fun w ↦ soOddWeightSubspace M W w ≠ ⊥
  have hSne : S.Nonempty := by
    obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hu0
    rw [← sum_soOddWeightProj M u]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hnot : w ∉ S := by rw [hemp]; simp
    simp only [S, Finset.mem_filter, hw, true_and, not_not] at hnot
    have hmem := soOddWeightProj_mem_weightSubspace hW huW w
    rw [hnot, Submodule.mem_bot] at hmem
    exact hmem
  obtain ⟨w, hwS, hmax⟩ := Finset.exists_max_image S (soOddRhoLevel r) hSne
  simp only [S, Finset.mem_filter] at hwS
  obtain ⟨v, hv_ws, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hwS.2
  refine ⟨w, v, hv_ws.1, hv0, fun x hvx ↦ by_contra fun hne ↦ hvx (hv_ws.2 x hne), fun i ↦ ?_⟩
  have he_ws : M.eOp i *ᵥ v ∈ soOddWeightSubspace M W (w + soOddSimpleRoot r i) := by
    refine ⟨hW.2.1 i v hv_ws.1, fun y hy ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases he : M.eOp i y x = 0
    · simp [he]
    · by_cases hvx : v x = 0
      · simp [hvx]
      · exfalso
        have hwx : M.wt x = w := by_contra fun hne ↦ hvx (hv_ws.2 x hne)
        have hwy := M.eOp_wt i y x he
        rw [hwx] at hwy
        exact hy hwy
  by_contra he0
  have hmem_img : w + soOddSimpleRoot r i ∈ Finset.univ.image M.wt := by
    obtain ⟨y, hy0⟩ : ∃ y, (M.eOp i *ᵥ v) y ≠ 0 := by
      by_contra h; push Not at h; exact he0 (funext h)
    have hwy : M.wt y = w + soOddSimpleRoot r i := by_contra fun hne ↦ hy0 (he_ws.2 y hne)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hwy⟩
  have hmem_S : w + soOddSimpleRoot r i ∈ S := by
    simp only [S, Finset.mem_filter, hmem_img, true_and]
    intro hbot'
    rw [hbot', Submodule.mem_bot] at he_ws
    exact he0 he_ws
  have hle := hmax (w + soOddSimpleRoot r i) hmem_S
  rw [soOddRhoLevel_add] at hle
  have hpos := soOddRhoLevel_simpleRoot_pos i
  omega

/-- Iterated lowering action `fOp i₁ (fOp i₂ ... v)` along a list of simple indices. -/
def applyFSeq (M : SoOddQMod r K s ι) : List (Fin r) → (ι → K) → (ι → K)
  | [], v => v
  | i :: l, v => M.fOp i *ᵥ applyFSeq M l v

/-- Sum of simple roots lowered by a list of simple indices. -/
def fSeqWeight (r : ℕ) : List (Fin r) → (Fin r → ℤ)
  | [] => 0
  | i :: l => soOddSimpleRoot r i + fSeqWeight r l

@[simp]
lemma applyFSeq_nil (M : SoOddQMod r K s ι) (v : ι → K) : applyFSeq M [] v = v := rfl

@[simp]
lemma applyFSeq_cons (M : SoOddQMod r K s ι) (i : Fin r) (l : List (Fin r)) (v : ι → K) :
    applyFSeq M (i :: l) v = M.fOp i *ᵥ applyFSeq M l v := rfl

@[simp]
lemma fSeqWeight_nil (r : ℕ) : fSeqWeight r [] = 0 := rfl

@[simp]
lemma fSeqWeight_cons (r : ℕ) (i : Fin r) (l : List (Fin r)) :
    fSeqWeight r (i :: l) = soOddSimpleRoot r i + fSeqWeight r l := rfl

lemma applyFSeq_wt {M : SoOddQMod r K s ι} {w : Fin r → ℤ} {v : ι → K}
    (hv : ∀ x, M.wt x ≠ w → v x = 0) :
    ∀ (l : List (Fin r)) (x : ι), M.wt x ≠ w - fSeqWeight r l → applyFSeq M l v x = 0
  | [], x, hx => hv x (by simpa using hx)
  | i :: l, x, hx => by
    simp only [applyFSeq_cons, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hf : M.fOp i x y = 0
    · simp [hf]
    · by_cases hy : applyFSeq M l v y = 0
      · simp [hy]
      · exfalso
        have hwy : M.wt y = w - fSeqWeight r l :=
          by_contra fun hne ↦ hy (applyFSeq_wt hv l y hne)
        have hwx := M.fOp_wt i x y hf
        apply hx
        rw [hwy] at hwx
        ext a
        have ha := congrFun hwx a
        simp only [Pi.add_apply, Pi.sub_apply, fSeqWeight_cons] at ha ⊢
        linarith

lemma soOddRhoLevel_fSeqWeight_pos :
    ∀ {l : List (Fin r)}, l ≠ [] → 0 < soOddRhoLevel r (fSeqWeight r l)
  | [], h => (h rfl).elim
  | [i], _ => by simpa [fSeqWeight_cons] using soOddRhoLevel_simpleRoot_pos i
  | i :: j :: l, _ => by
    rw [fSeqWeight_cons, soOddRhoLevel_add]
    have h1 := soOddRhoLevel_simpleRoot_pos i
    have h2 := soOddRhoLevel_fSeqWeight_pos (l := j :: l) (List.cons_ne_nil _ _)
    omega

/-- The span of all lowering sequences applied to a highest-weight vector is a submodule. -/
lemma span_applyFSeq_isSoOddSubmod {M : SoOddQMod r K s ι} {w : Fin r → ℤ} {v : ι → K}
    (hv : IsSoOddHW M w v) :
    IsSoOddSubmod M (Submodule.span K (Set.range fun l : List (Fin r) ↦ applyFSeq M l v)) := by
  let U := Submodule.span K (Set.range fun l : List (Fin r) ↦ applyFSeq M l v)
  have hv_wt : ∀ x, M.wt x ≠ w → v x = 0 := fun x hx ↦ by_contra fun hvx ↦ hx (hv.1 x hvx)
  have hmem : ∀ l, applyFSeq M l v ∈ U := fun l ↦ Submodule.subset_span ⟨l, rfl⟩
  have hlin_closure : ∀ (T : (ι → K) →ₗ[K] (ι → K)), (∀ l, T (applyFSeq M l v) ∈ U) →
      ∀ u ∈ U, T u ∈ U := fun T hT u hu ↦ by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact U.zero_mem)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact U.add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact U.smul_mem c hx) hu
    rintro _ ⟨l, rfl⟩
    exact hT l
  refine ⟨?_, ?_, ?_⟩
  · intro u hu w0
    refine hlin_closure (soOddWeightProj M w0) (fun l ↦ ?_) u hu
    by_cases heq : w - fSeqWeight r l = w0
    · have hproj : soOddWeightProj M w0 (applyFSeq M l v) = applyFSeq M l v := by
        ext x; rw [soOddWeightProj_apply]
        by_cases hx : M.wt x = w0
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          exact (applyFSeq_wt hv_wt l x (by rwa [heq])).symm
      rw [hproj]; exact hmem l
    · have hproj : soOddWeightProj M w0 (applyFSeq M l v) = 0 := by
        ext x; rw [soOddWeightProj_apply, Pi.zero_apply]
        split_ifs with hx
        · exact applyFSeq_wt hv_wt l x (by rw [hx]; exact Ne.symm heq)
        · rfl
      rw [hproj]; exact U.zero_mem
  · intro i u hu
    refine hlin_closure (Matrix.toLin' (M.eOp i)) (fun l ↦ ?_) u hu
    induction l with
    | nil =>
      change M.eOp i *ᵥ v ∈ U
      rw [hv.2 i]; exact U.zero_mem
    | cons j l ih =>
      change M.eOp i *ᵥ (M.fOp j *ᵥ applyFSeq M l v) ∈ U
      have hcomm : M.eOp i *ᵥ (M.fOp j *ᵥ applyFSeq M l v) =
          M.fOp j *ᵥ (M.eOp i *ᵥ applyFSeq M l v) +
            (M.eOp i * M.fOp j - M.fOp j * M.eOp i) *ᵥ applyFSeq M l v := by
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; abel
      have hfU : ∀ z ∈ U, M.fOp j *ᵥ z ∈ U :=
        hlin_closure (Matrix.toLin' (M.fOp j)) fun l' ↦ hmem (j :: l')
      rw [hcomm, M.comm_eq i j]
      refine U.add_mem (hfU _ ih) ?_
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hdiag : (Matrix.diagonal fun x ↦
            qInt (soOddQi r s i) (soOddCoroot r i (M.wt x))) *ᵥ applyFSeq M l v =
            qInt (soOddQi r s i) (soOddCoroot r i (w - fSeqWeight r l)) • applyFSeq M l v := by
          ext x
          rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
          by_cases hx : applyFSeq M l v x = 0
          · simp [hx]
          · have hwx : M.wt x = w - fSeqWeight r l :=
              by_contra fun hne ↦ hx (applyFSeq_wt hv_wt l x hne)
            rw [hwx]
        rw [hdiag]
        exact U.smul_mem _ (hmem l)
      · simp [hij]
  · intro i u hu
    exact hlin_closure (Matrix.toLin' (M.fOp i)) (fun l ↦ hmem (i :: l)) u hu

/-- An irreducible submodule is spanned by the lowering sequences of any nonzero highest-weight
vector. -/
theorem irred_eq_span_applyFSeq {M : SoOddQMod r K s ι} {W : Submodule K (ι → K)}
    (hW : IsSoOddIrredSubmod M W) {w : Fin r → ℤ} {v : ι → K}
    (hvW : v ∈ W) (hv0 : v ≠ 0) (hv : IsSoOddHW M w v) :
    W = Submodule.span K (Set.range fun l : List (Fin r) ↦ applyFSeq M l v) := by
  let U := Submodule.span K (Set.range fun l : List (Fin r) ↦ applyFSeq M l v)
  have hU_le : U ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    induction l with
    | nil => exact hvW
    | cons i l ih => exact hW.1.2.2 i _ ih
  have hU_ne : U ≠ ⊥ := fun hbot ↦ hv0 (by
    have hmem : v ∈ U := Submodule.subset_span ⟨[], rfl⟩
    rwa [hbot, Submodule.mem_bot] at hmem)
  rcases hW.2.2 U (span_applyFSeq_isSoOddSubmod hv) hU_le with hbot | hEq
  · exact (hU_ne hbot).elim
  · exact hEq.symm

/-- Every nonzero weight `u` of an irreducible submodule with highest weight `w` has the form
`w - fSeqWeight r l`. -/
lemma irred_weight_eq_sub_fSeqWeight {M : SoOddQMod r K s ι} {W : Submodule K (ι → K)}
    (hW : IsSoOddIrredSubmod M W) {w : Fin r → ℤ} {v : ι → K}
    (hvW : v ∈ W) (hv0 : v ≠ 0) (hv : IsSoOddHW M w v)
    {u : Fin r → ℤ} (hu : soOddWeightSubspace M W u ≠ ⊥) :
    ∃ l : List (Fin r), u = w - fSeqWeight r l := by
  have hv_wt : ∀ x, M.wt x ≠ w → v x = 0 := fun x hx ↦ by_contra fun hvx ↦ hx (hv.1 x hvx)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  have hz_proj : soOddWeightProj M u z = z := by
    ext x; rw [soOddWeightProj_apply]; by_cases hx : M.wt x = u
    · simp [hx]
    · simp [hx, hz.2 x hx]
  by_contra hno
  push Not at hno
  have hzero : ∀ y ∈ W, soOddWeightProj M u y = 0 := by
    rw [irred_eq_span_applyFSeq hW hvW hv0 hv]
    intro y hy
    refine Submodule.span_induction ?_ (map_zero _)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hy
    rintro _ ⟨l, rfl⟩
    ext x
    rw [soOddWeightProj_apply, Pi.zero_apply]
    split_ifs with hx
    · exact applyFSeq_wt hv_wt l x (by rw [hx]; exact hno l)
    · rfl
  exact hz0 (hz_proj.symm.trans (hzero z hz.1))

/-- The highest-weight space of an irreducible submodule is 1-dimensional and spanned by `v`. -/
theorem irred_weightSpace_hw_eq_span {M : SoOddQMod r K s ι} {W : Submodule K (ι → K)}
    (hW : IsSoOddIrredSubmod M W) {w : Fin r → ℤ} {v : ι → K}
    (hvW : v ∈ W) (hv0 : v ≠ 0) (hv : IsSoOddHW M w v) :
    soOddWeightSubspace M W w = Submodule.span K {v} := by
  have hv_wt : ∀ x, M.wt x ≠ w → v x = 0 := fun x hx ↦ by_contra fun hvx ↦ hx (hv.1 x hvx)
  apply le_antisymm
  · intro z ⟨hzW, hzWt⟩
    have hz_proj : soOddWeightProj M w z = z := by
      ext x; rw [soOddWeightProj_apply]; by_cases hx : M.wt x = w
      · simp [hx]
      · simp [hx, hzWt x hx]
    rw [← hz_proj]
    rw [irred_eq_span_applyFSeq hW hvW hv0 hv] at hzW
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hzW
    rintro _ ⟨l, rfl⟩
    cases l with
    | nil =>
      have hvp : soOddWeightProj M w v = v := by
        ext x; rw [soOddWeightProj_apply]; by_cases hx : M.wt x = w
        · simp [hx]
        · simp [hx, hv_wt x hx]
      dsimp only
      rw [applyFSeq_nil, hvp]
      exact Submodule.subset_span (Set.mem_singleton v)
    | cons i l' =>
      have hne : w ≠ w - fSeqWeight r (i :: l') := by
        intro heq
        have h1 := congrArg (soOddRhoLevel r) heq
        have hsub : soOddRhoLevel r (w - fSeqWeight r (i :: l')) =
            soOddRhoLevel r w - soOddRhoLevel r (fSeqWeight r (i :: l')) := by
          have := soOddRhoLevel_add r (w - fSeqWeight r (i :: l')) (fSeqWeight r (i :: l'))
          rw [sub_add_cancel] at this; omega
        have hpos := soOddRhoLevel_fSeqWeight_pos (l := i :: l') (List.cons_ne_nil _ _)
        omega
      have h0 : soOddWeightProj M w (applyFSeq M (i :: l') v) = 0 := by
        ext x; rw [soOddWeightProj_apply, Pi.zero_apply]
        split_ifs with hx
        · exact applyFSeq_wt hv_wt (i :: l') x (by rw [hx]; exact hne)
        · rfl
      rw [h0]; exact Submodule.zero_mem _
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨hvW, hv_wt⟩

lemma irred_weightSpace_hw_finrank_eq_one {M : SoOddQMod r K s ι} {W : Submodule K (ι → K)}
    (hW : IsSoOddIrredSubmod M W) {w : Fin r → ℤ} {v : ι → K}
    (hvW : v ∈ W) (hv0 : v ≠ 0) (hv : IsSoOddHW M w v) :
    Module.finrank K (soOddWeightSubspace M W w) = 1 := by
  rw [irred_weightSpace_hw_eq_span hW hvW hv0 hv, finrank_span_singleton hv0]

/-- Schur's lemma on an irreducible submodule: any `SoOddQHom` mapping a highest-weight vector `v`
into `c • v` acts as scalar multiplication by `c` on the entire submodule. -/
theorem irred_hom_scalar_of_apply_hw {M : SoOddQMod r K s ι} {W : Submodule K (ι → K)}
    (hW : IsSoOddIrredSubmod M W) {w : Fin r → ℤ} {v : ι → K}
    (hvW : v ∈ W) (hv0 : v ≠ 0) (hv : IsSoOddHW M w v)
    (f : SoOddQHom M M) (c : K) (hfv : f.toMatrix *ᵥ v = c • v) :
    ∀ u ∈ W, f.toMatrix *ᵥ u = c • u := by
  have hseq : ∀ l, f.toMatrix *ᵥ applyFSeq M l v = c • applyFSeq M l v := by
    intro l
    induction l with
    | nil => exact hfv
    | cons i l ih =>
      rw [applyFSeq_cons, Matrix.mulVec_mulVec, f.comm_f i, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul]
  intro u hu
  rw [irred_eq_span_applyFSeq hW hvW hv0 hv] at hu
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [Matrix.mulVec_add, ha, hb, smul_add])
    (fun a x _ hx ↦ by rw [Matrix.mulVec_smul, hx, smul_comm]) hu
  rintro _ ⟨l, rfl⟩
  exact hseq l

/-- Uniqueness of the highest weight of an irreducible submodule. -/
lemma irred_hw_weight_unique {M : SoOddQMod r K s ι} {W : Submodule K (ι → K)}
    (hW : IsSoOddIrredSubmod M W) {w₁ w₂ : Fin r → ℤ} {v₁ v₂ : ι → K}
    (hv₁W : v₁ ∈ W) (hv₁0 : v₁ ≠ 0) (hv₁ : IsSoOddHW M w₁ v₁)
    (hv₂W : v₂ ∈ W) (hv₂0 : v₂ ≠ 0) (hv₂ : IsSoOddHW M w₂ v₂) : w₁ = w₂ := by
  have hws₁ : soOddWeightSubspace M W w₁ ≠ ⊥ := fun h ↦ hv₁0 (by
    have hm : v₁ ∈ soOddWeightSubspace M W w₁ :=
      ⟨hv₁W, fun x hx ↦ by_contra fun h0 ↦ hx (hv₁.1 x h0)⟩
    rwa [h, Submodule.mem_bot] at hm)
  have hws₂ : soOddWeightSubspace M W w₂ ≠ ⊥ := fun h ↦ hv₂0 (by
    have hm : v₂ ∈ soOddWeightSubspace M W w₂ :=
      ⟨hv₂W, fun x hx ↦ by_contra fun h0 ↦ hx (hv₂.1 x h0)⟩
    rwa [h, Submodule.mem_bot] at hm)
  obtain ⟨l₁, hl₁⟩ := irred_weight_eq_sub_fSeqWeight hW hv₂W hv₂0 hv₂ hws₁
  obtain ⟨l₂, hl₂⟩ := irred_weight_eq_sub_fSeqWeight hW hv₁W hv₁0 hv₁ hws₂
  cases l₂ with
  | nil => simpa using hl₂.symm
  | cons i l' =>
    exfalso
    have hsum : w₁ = w₁ - fSeqWeight r (i :: l') - fSeqWeight r l₁ := by
      conv_lhs => rw [hl₁, hl₂]
    have hpos := soOddRhoLevel_fSeqWeight_pos (l := i :: l') (List.cons_ne_nil _ _)
    have hnonneg : 0 ≤ soOddRhoLevel r (fSeqWeight r l₁) := by
      cases l₁ with
      | nil =>
        rw [fSeqWeight_nil]
        have h0 := soOddRhoLevel_add r 0 0
        rw [add_zero] at h0
        omega
      | cons j l'' => exact (soOddRhoLevel_fSeqWeight_pos (List.cons_ne_nil j l'')).le
    have h1 := congrArg (soOddRhoLevel r) hsum
    have hsub : ∀ a b : Fin r → ℤ,
        soOddRhoLevel r (a - b) = soOddRhoLevel r a - soOddRhoLevel r b :=
      fun a b ↦ by
        have := soOddRhoLevel_add r (a - b) b; rw [sub_add_cancel] at this; omega
    rw [hsub, hsub] at h1
    omega

/-- Doubled Casimir exponent $C(w) = \langle w, w \rangle + 2 \langle 2\rho, w \rangle$ matching the
ribbon twist eigenvalue $s^{C(w)}$ in `spinorPowTwist_apply_hw`. -/
def soOddCasimir (r : ℕ) (w : Fin r → ℤ) : ℤ :=
  soOddWeightDot r w w + 2 * soOddWeightDot r (soOddTwoRho r) w

@[simp]
lemma soOddCasimir_def (r : ℕ) (w : Fin r → ℤ) :
    soOddCasimir r w = soOddWeightDot r w w + 2 * soOddWeightDot r (soOddTwoRho r) w := rfl

/-- Strict Casimir inequality: if `u` is dominant and `w - u` is a nonempty sum of simple roots,
then `soOddCasimir r u < soOddCasimir r w`. -/
theorem soOddCasimir_lt_of_sub_fSeqWeight {u w : Fin r → ℤ} (hu : IsSoOddDom r u)
    {l : List (Fin r)} (hl : l ≠ []) (hwu : w - u = fSeqWeight r l) :
    soOddCasimir r u < soOddCasimir r w := by
  have hdiff : soOddCasimir r w - soOddCasimir r u =
      soOddWeightDot r (w - u) (w - u) +
        2 * soOddWeightDot r (w - u) (u + soOddTwoRho r) := by
    simp only [soOddCasimir_def, soOddWeightDot_apply, Pi.sub_apply, Pi.add_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have h1 : 0 < soOddWeightDot r (w - u) (w - u) := by
    have hne : w - u ≠ 0 := by
      intro h0
      have hpos := soOddRhoLevel_fSeqWeight_pos hl
      rw [← hwu, h0] at hpos
      have h0' := soOddRhoLevel_add r 0 0
      rw [add_zero] at h0'
      omega
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, (w - u) a₀ ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    rw [soOddWeightDot_apply]
    exact Finset.sum_pos' (fun a _ ↦ mul_self_nonneg _)
      ⟨a₀, Finset.mem_univ a₀, mul_self_pos.mpr ha₀⟩
  have hdot_pos : ∀ i : Fin r, 0 < soOddWeightDot r (soOddSimpleRoot r i) (u + soOddTwoRho r) := by
    intro i
    rw [soOddWeightDot_simpleRoot, soOddKExp_apply]
    have ⟨hpos, hanti⟩ := isSoOddDom_add_twoRho hu
    split_ifs with hi
    · have hlt := hanti i ⟨i.1 + 1, hi⟩ (by change i.1 < i.1 + 1; omega)
      simp only [Pi.add_apply] at hlt ⊢; omega
    · have hp := hpos i
      simp only [Pi.add_apply] at hp ⊢; omega
  have h2 : ∀ l' : List (Fin r), 0 ≤ soOddWeightDot r (fSeqWeight r l') (u + soOddTwoRho r) := by
    intro l'
    induction l' with
    | nil => simp
    | cons i l'' ih =>
      rw [fSeqWeight_cons, soOddWeightDot_add_left]
      have := hdot_pos i; omega
  have h2' := h2 l
  rw [← hwu] at h2'
  omega

end HighestWeightTheory

end CategoryTheory
