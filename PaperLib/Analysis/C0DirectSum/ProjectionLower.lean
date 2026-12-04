module

public import PaperLib.Analysis.C0DirectSum.Theory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype

import PaperLib.Analysis.BanachLocalTheory.Kahane
import PaperLib.Analysis.BanachLocalTheory.TypeCotype
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Pairwise Non-Isomorphism of $c_0$, `c0SumL1`, and `c0SumL2`

This module proves the pairwise topological non-isomorphism of the three Banach spaces
`C₀(ℕ, 𝕜)`, `NormedSpace.c0SumL1 𝕜`, and `NormedSpace.c0SumL2 𝕜` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Rademacher cotype `2` of `ℓ¹`-direct sums and of the duals of `C₀(ℕ, 𝕜)` and `c0SumL2 𝕜`**:
   - Any `ℓ¹`-direct sum `lp G 1` of normed spaces with Rademacher cotype `2` and constant `1` has
     Rademacher cotype `2` with constant `√2`.
   - Consequently `(C₀(ℕ, 𝕜))^* ≃ₗᵢ[𝕜] ℓ¹(ℕ, 𝕜)` and
     `(c0SumL2 𝕜)^* ≃ₗᵢ[𝕜] (⨁_n (ℓ₂^{n+1})^*)_{ℓ¹}` both have Rademacher cotype `2` with constant
     `√2`.
2. **Failure of Rademacher cotype `2` on `(c0SumL1 𝕜)^*`**:
   - `(c0SumL1 𝕜)^* ≃ₗᵢ[𝕜] (⨁_n (ℓ₁^{n+1})^*)_{ℓ¹}` contains isometric copies of `ℓ_∞^n` for
     every `n`, so it cannot satisfy Rademacher cotype `2` with any constant `C`; hence
     `c0SumL1 𝕜 ≇ C₀(ℕ, 𝕜)` and `c0SumL1 𝕜 ≇ c0SumL2 𝕜`.
3. **Factorization lower bound and `c0SumL2 𝕜 ≇ C₀(ℕ, 𝕜)`**:
   - Any factorization `id_{ℓ₂^n} = A ∘ B` through `ℓ_∞^N` satisfies `n ≤ √3 · √n · ‖A‖ · ‖B‖`
     (via the Khintchine `L¹`–`L²` bound on `u_σ = n^{-1/2} ∑_k σ_k e_k`).
   - Since `C0DirectSum.projFinset` approximates `Φ ∘ single n` uniformly on `ℓ₂^{n+1}` for large
     `N`, an isomorphism `Φ : c0SumL2 𝕜 ≃L[𝕜] C₀(ℕ, 𝕜)` would yield uniform `ℓ_∞^N` factorizations
     of `id_{ℓ₂^{n+1}}` with `‖A‖ ‖B‖ ≤ 2 ‖Φ‖ ‖Φ⁻¹‖`, a contradiction for large `n`.

## Main declarations

- `PaperLib.NormedSpace.hasCotype_two_of_lp_one_of_hasCotype_two`:
  `ℓ¹`-direct sums of cotype-`(2, 1)` normed spaces have Rademacher cotype `2` with constant `√2`.
- `PaperLib.NormedSpace.isEmpty_continuousLinearEquiv_c0SumL1_zeroAtInfty`:
  `IsEmpty (c0SumL1 𝕜 ≃L[𝕜] C₀(ℕ, 𝕜))`.
- `PaperLib.NormedSpace.isEmpty_continuousLinearEquiv_c0SumL1_c0SumL2`:
  `IsEmpty (c0SumL1 𝕜 ≃L[𝕜] c0SumL2 𝕜)`.
- `PaperLib.NormedSpace.factorization_ell2_through_ellInfty_lower_bound`:
  quantitative lower bound `n ≤ √3 · √n · ‖A‖ · ‖B‖` for any factorization `A ∘ B = id_{ℓ₂^n}`
  through `ℓ_∞^N`.
- `PaperLib.NormedSpace.isEmpty_continuousLinearEquiv_c0SumL2_zeroAtInfty`:
  `IsEmpty (c0SumL2 𝕜 ≃L[𝕜] C₀(ℕ, 𝕜))`.

## References

- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics **233**, Springer, Cham, 2016; DOI `10.1007/978-3-319-31557-7`.
- J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I and II*, Classics in Mathematics,
  Springer, Berlin, 1996; DOI `10.1007/978-3-662-53294-2`.
- A. Pełczyński, *Projections in certain Banach spaces*, Studia Math. **19** (1960), 209–228;
  DOI `10.4064/sm-19-2-209-228`.
-/

public section

noncomputable section

open Filter Finset NormedSpace Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal ZeroAtInfty

namespace PaperLib.NormedSpace

open C0DirectSum
open PaperLib.BanachLocalTheory

/-! ### Section 1: Dual Rademacher cotype `2` of `C₀(ℕ, 𝕜)` and `c0SumL2 𝕜`, vs `c0SumL1 𝕜` -/

section DualCotypeObstruction

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Rademacher cotype `2` of `ℓ¹`-direct sums of cotype-`(2, 1)` spaces**: if each fiber `G k`
satisfies `TauCeti.HasCotype (G k) 2 1`, then the `ℓ¹`-direct sum `lp G 1` satisfies
`TauCeti.HasCotype (lp G 1) 2 (Real.toNNReal √2)`. -/
theorem hasCotype_two_of_lp_one_of_hasCotype_two {ι : Type*} {G : ι → Type*}
    [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
    (hG : ∀ k, TauCeti.HasCotype (G k) 2 1) :
    TauCeti.HasCotype (lp G 1) 2 (Real.toNNReal √2) := by
  classical
  rw [TauCeti.hasCotype_iff]
  intro n y
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have htrunc (s : Finset ι) :
      ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖ ≤
        √2 * TauCeti.rademacherSecondMoment y := by
    have hmink : ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖ ≤
        ∑ k ∈ s, ‖WithLp.toLp 2 (fun i : Fin n ↦ y i k)‖ := by
      let u : ι → PiLp 2 (fun _ : Fin n ↦ ℝ) := fun k ↦ WithLp.toLp 2 (fun i ↦ ‖y i k‖)
      have hsum_eq : WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖) = ∑ k ∈ s, u k := by
        ext i; simp [u]
      rw [hsum_eq]
      exact (norm_sum_le s u).trans_eq
        (sum_congr rfl fun k _ ↦ PiLp.norm_norm (WithLp.toLp 2 (fun i ↦ y i k)))
    have hkhin (k : ι) : ‖WithLp.toLp 2 (fun i : Fin n ↦ y i k)‖ ≤
        √2 * 𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i k‖ := by
      have hk_cotype : ‖WithLp.toLp 2 (fun i : Fin n ↦ y i k)‖ ≤
          TauCeti.rademacherSecondMoment (fun i ↦ y i k) := by
        simpa using TauCeti.hasCotype_iff.1 (hG k) n (fun i ↦ y i k)
      have hk_kah : (1 / √2) * TauCeti.rademacherSecondMoment (fun i ↦ y i k) ≤
          TauCeti.rademacherMomentKhintchine 1 (fun i ↦ y i k) :=
        one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one
          (fun i ↦ y i k)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hsqrt2_pos, mul_comm] at hk_kah
      have hm1 : TauCeti.rademacherMomentKhintchine 1 (fun i ↦ y i k) =
          𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i k‖ := by
        simp [TauCeti.rademacherMoment_def_khintchine]
      exact hk_cotype.trans (hm1 ▸ hk_kah)
    have hcoord_sum (ε : Fin n → ℤˣ) :
        ∑ k ∈ s, ‖∑ i : Fin n, ε i • y i k‖ ≤ ‖∑ i : Fin n, ε i • y i‖ := by
      let evalK (k : ι) : lp G 1 →+ G k :=
        { toFun := fun f ↦ f k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have happly (k : ι) : (∑ i : Fin n, ε i • y i) k = ∑ i : Fin n, ε i • y i k := by
        change evalK k (∑ i : Fin n, ε i • y i) = _
        rw [map_sum]
        exact sum_congr rfl fun i _ ↦ by rw [Units.smul_def, map_zsmul]; rfl
      have hle := lp.sum_rpow_le_norm_rpow (p := (1 : ℝ≥0∞)) one_pos (∑ i : Fin n, ε i • y i) s
      simp only [ENNReal.toReal_one, Real.rpow_one] at hle
      exact (sum_congr rfl fun k _ ↦ by rw [← happly k]).trans_le hle
    calc ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖
        ≤ ∑ k ∈ s, ‖WithLp.toLp 2 (fun i : Fin n ↦ y i k)‖ := hmink
      _ ≤ ∑ k ∈ s, √2 * 𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i k‖ :=
          sum_le_sum fun k _ ↦ hkhin k
      _ = √2 * 𝔼 ε : Fin n → ℤˣ, ∑ k ∈ s, ‖∑ i : Fin n, ε i • y i k‖ := by
          rw [← mul_sum, ← Finset.expect_sum_comm]
      _ ≤ √2 * 𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i‖ :=
          mul_le_mul_of_nonneg_left (expect_le_expect fun ε _ ↦ hcoord_sum ε) hsqrt2_pos.le
      _ = √2 * TauCeti.rademacherMomentKhintchine 1 y := by
          simp [TauCeti.rademacherMoment_def_khintchine]
      _ ≤ √2 * TauCeti.rademacherSecondMoment y :=
          mul_le_mul_of_nonneg_left
            (TauCeti.rademacherMoment_one_le_rademacherSecondMoment y) hsqrt2_pos.le
  have htend_coord (i : Fin n) :
      Tendsto (fun s : Finset ι ↦ ∑ k ∈ s, ‖y i k‖) atTop (𝓝 ‖y i‖) := by
    have hsum : Tendsto (fun s : Finset ι ↦ ∑ k ∈ s, ‖y i k‖ ^ (1 : ℝ≥0∞).toReal)
        atTop (𝓝 (‖y i‖ ^ (1 : ℝ≥0∞).toReal)) := by
      rw [lp.norm_rpow_eq_tsum (by simp)]
      exact ((lp.memℓp (y i)).summable (by simp)).hasSum
    simpa [ENNReal.toReal_one, Real.rpow_one] using hsum
  have htend : Tendsto (fun s : Finset ι ↦ ‖WithLp.toLp 2 (fun i : Fin n ↦ ∑ k ∈ s, ‖y i k‖)‖)
      atTop (𝓝 ‖WithLp.toLp 2 y‖) := by
    rw [← PiLp.norm_norm (WithLp.toLp 2 y)]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).norm.tendsto _).comp
      (tendsto_pi_nhds.2 htend_coord)
  exact le_of_tendsto htend (Eventually.of_forall htrunc)

private def dualCongrOfCLE {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (Φ : E ≃L[𝕜] F) :
    StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.precomp 𝕜 Φ.toContinuousLinearMap)
    (ContinuousLinearMap.precomp 𝕜 Φ.symm.toContinuousLinearMap)
    (fun f ↦ ContinuousLinearMap.ext fun y ↦ by simp)
    (fun g ↦ ContinuousLinearMap.ext fun x ↦ by simp)

private theorem hasCotype_strongDual_zeroAtInfty :
    TauCeti.HasCotype (StrongDual 𝕜 C₀(ℕ, 𝕜)) 2 (Real.toNNReal √2) := by
  let eDual : StrongDual 𝕜 C₀(ℕ, 𝕜) ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm
  have h1 : TauCeti.HasCotype (lp (fun _ : ℕ ↦ 𝕜) 1) 2 (Real.toNNReal √2) :=
    hasCotype_two_of_lp_one_of_hasCotype_two fun _ ↦
      TauCeti.hasCotype_two_of_innerProductSpace 𝕜 𝕜
  exact h1.of_linearIsometry eDual.toLinearIsometry

private theorem hasCotype_strongDual_c0SumL2 :
    TauCeti.HasCotype (StrongDual 𝕜 (c0SumL2 𝕜)) 2 (Real.toNNReal √2) := by
  let eDual :=
    (C0DirectSum.dualEquiv 𝕜 (fun n : ℕ ↦ PiLp 2 (fun _ : Fin (n + 1) ↦ 𝕜))).symm
  have hfiber (n : ℕ) :
      TauCeti.HasCotype (StrongDual 𝕜 (PiLp 2 (fun _ : Fin (n + 1) ↦ 𝕜))) 2 1 := by
    have htype : TauCeti.HasType (PiLp 2 (fun _ : Fin (n + 1) ↦ 𝕜)) 2 1 :=
      TauCeti.hasType_two_of_innerProductSpace 𝕜 (EuclideanSpace 𝕜 (Fin (n + 1)))
    exact htype.strongDual_hasCotype (p := 2) (q := 2) (by norm_num) ENNReal.ofNat_ne_top
  exact (hasCotype_two_of_lp_one_of_hasCotype_two hfiber).of_linearIsometry eDual.toLinearIsometry

private def linftyToDualL1 (m : ℕ) :
    PiLp ∞ (fun _ : Fin m ↦ 𝕜) →ₗᵢ[𝕜] StrongDual 𝕜 (PiLp 1 (fun _ : Fin m ↦ 𝕜)) where
  toFun c :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∑ i : Fin m, WithLp.ofLp c i * WithLp.ofLp v i
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact sum_congr rfl fun i _ ↦ by ring }
      ‖c‖ fun v ↦ by
        calc ‖∑ i : Fin m, WithLp.ofLp c i * WithLp.ofLp v i‖
            ≤ ∑ i : Fin m, ‖WithLp.ofLp c i * WithLp.ofLp v i‖ := norm_sum_le _ _
          _ = ∑ i : Fin m, ‖WithLp.ofLp c i‖ * ‖WithLp.ofLp v i‖ := by simp_rw [norm_mul]
          _ ≤ ∑ i : Fin m, ‖c‖ * ‖WithLp.ofLp v i‖ := sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (PiLp.norm_apply_le c i) (norm_nonneg _)
          _ = ‖c‖ * ∑ i : Fin m, ‖WithLp.ofLp v i‖ := by rw [← mul_sum]
          _ = ‖c‖ * ‖v‖ := by rw [PiLp.norm_eq_of_L1]
  map_add' a b := by
    ext v
    change (∑ i : Fin m, (WithLp.ofLp a i + WithLp.ofLp b i) * WithLp.ofLp v i) =
      (∑ i : Fin m, WithLp.ofLp a i * WithLp.ofLp v i) +
        ∑ i : Fin m, WithLp.ofLp b i * WithLp.ofLp v i
    simp_rw [add_mul, Finset.sum_add_distrib]
  map_smul' a b := by
    ext v
    change (∑ i : Fin m, (a * WithLp.ofLp b i) * WithLp.ofLp v i) =
      a * ∑ i : Fin m, WithLp.ofLp b i * WithLp.ofLp v i
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  norm_map' c := by
    let Φc : StrongDual 𝕜 (PiLp 1 (fun _ : Fin m ↦ 𝕜)) :=
      LinearMap.mkContinuous
        { toFun := fun v ↦ ∑ i : Fin m, WithLp.ofLp c i * WithLp.ofLp v i
          map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a v ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact sum_congr rfl fun i _ ↦ by ring }
        ‖c‖ fun v ↦ by
          calc ‖∑ i : Fin m, WithLp.ofLp c i * WithLp.ofLp v i‖
              ≤ ∑ i : Fin m, ‖WithLp.ofLp c i * WithLp.ofLp v i‖ := norm_sum_le _ _
            _ = ∑ i : Fin m, ‖WithLp.ofLp c i‖ * ‖WithLp.ofLp v i‖ := by simp_rw [norm_mul]
            _ ≤ ∑ i : Fin m, ‖c‖ * ‖WithLp.ofLp v i‖ := sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (PiLp.norm_apply_le c i) (norm_nonneg _)
            _ = ‖c‖ * ∑ i : Fin m, ‖WithLp.ofLp v i‖ := by rw [← mul_sum]
            _ = ‖c‖ * ‖v‖ := by rw [PiLp.norm_eq_of_L1]
    change ‖Φc‖ = ‖c‖
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _) ?_
    rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · simp
    · refine ciSup_le fun i ↦ ?_
      let eᵢ : PiLp 1 (fun _ : Fin m ↦ 𝕜) := WithLp.toLp 1 (Pi.single (M := fun _ ↦ 𝕜) i 1)
      have he_norm : ‖eᵢ‖ = 1 := by
        rw [PiLp.norm_eq_of_L1, Finset.sum_eq_single i]
        · simp [eᵢ]
        · intro j _ hij; simp [eᵢ, Pi.single_eq_of_ne hij]
        · intro hi; exact (hi (mem_univ i)).elim
      have heval : (∑ j : Fin m, WithLp.ofLp c j * WithLp.ofLp eᵢ j) = WithLp.ofLp c i := by
        rw [Finset.sum_eq_single i]
        · simp [eᵢ]
        · intro j _ hij; simp [eᵢ, Pi.single_eq_of_ne hij]
        · intro hi; exact (hi (mem_univ i)).elim
      calc ‖WithLp.ofLp c i‖ = ‖Φc eᵢ‖ := by simp [Φc, heval]
        _ ≤ ‖Φc‖ * ‖eᵢ‖ := Φc.le_opNorm eᵢ
        _ = ‖Φc‖ := by rw [he_norm, mul_one]

private def dualSingleL1 (n : ℕ) :
    StrongDual 𝕜 (PiLp 1 (fun _ : Fin (n + 1) ↦ 𝕜)) →ₗᵢ[𝕜] StrongDual 𝕜 (c0SumL1 𝕜) where
  toFun φ := φ.comp (C0DirectSum.proj 𝕜 (fun k : ℕ ↦ PiLp 1 (fun _ : Fin (k + 1) ↦ 𝕜)) n)
  map_add' φ ψ := by ext x; rfl
  map_smul' c φ := by ext x; rfl
  norm_map' φ := by
    let P := C0DirectSum.proj 𝕜 (fun k : ℕ ↦ PiLp 1 (fun _ : Fin (k + 1) ↦ 𝕜)) n
    let S := C0DirectSum.single (𝕜 := 𝕜) (X := fun k : ℕ ↦ PiLp 1 (fun _ : Fin (k + 1) ↦ 𝕜)) n
    refine le_antisymm ?_ ?_
    · calc ‖φ.comp P‖ ≤ ‖φ‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le φ P
        _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (C0DirectSum.norm_proj_le n) (norm_nonneg φ)
        _ = ‖φ‖ := mul_one _
    · refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg (φ.comp P)) fun v ↦ ?_
      have hv : (φ.comp P) (S v) = φ v := by
        change φ (P (S v)) = φ v
        have hp : P (S v) = v :=
          DFunLike.congr_fun
            (C0DirectSum.proj_comp_single_same (𝕜 := 𝕜)
              (X := fun k : ℕ ↦ PiLp 1 (fun _ : Fin (k + 1) ↦ 𝕜)) n) v
        rw [hp]
      calc ‖φ v‖ = ‖(φ.comp P) (S v)‖ := by rw [hv]
        _ ≤ ‖φ.comp P‖ * ‖S v‖ := (φ.comp P).le_opNorm (S v)
        _ = ‖φ.comp P‖ * ‖v‖ := by rw [C0DirectSum.norm_single]

private theorem not_hasCotype_strongDual_c0SumL1 (C : ℝ≥0) :
    ¬ TauCeti.HasCotype (StrongDual 𝕜 (c0SumL1 𝕜)) 2 C := by
  intro hcot
  have key : (2⁻¹ : ℝ) ≤ 0 :=
    TauCeti.le_of_forall_rpow_le_mul_rpow (C := C) fun n ↦ by
      let isoBlock : PiLp ∞ (fun _ : Fin (n + 1) ↦ 𝕜) →ₗᵢ[𝕜] StrongDual 𝕜 (c0SumL1 𝕜) :=
        (dualSingleL1 (𝕜 := 𝕜) n).comp (linftyToDualL1 (n + 1))
      have hcot_inf : TauCeti.HasCotype (PiLp ∞ (fun _ : Fin (n + 1) ↦ 𝕜)) 2 C :=
        hcot.of_linearIsometry isoBlock
      let eᵢ (i : Fin (n + 1)) : PiLp ∞ (fun _ : Fin (n + 1) ↦ 𝕜) :=
        WithLp.toLp ∞ (Pi.single (M := fun _ ↦ 𝕜) i 1)
      have he_norm (i : Fin (n + 1)) : ‖eᵢ i‖ = 1 := by
        rw [PiLp.norm_eq_ciSup]
        refine le_antisymm (ciSup_le fun j ↦ ?_) (le_ciSup_of_le (Finite.bddAbove_range _) i ?_)
        · change ‖Pi.single (M := fun _ ↦ 𝕜) i 1 j‖ ≤ 1
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_eq_of_ne hji]
        · simp [eᵢ]
      have hsum_le (ε : Fin (n + 1) → ℤˣ) : ‖∑ i : Fin (n + 1), ε i • eᵢ i‖ ≤ 1 := by
        rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun j ↦ ?_
        have happly : (∑ i : Fin (n + 1), ε i • eᵢ i).ofLp j = (ε j : 𝕜) := by
          simp only [eᵢ, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Units.smul_def,
            ← Int.cast_smul_eq_zsmul 𝕜, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, mem_univ, ite_true]
        rw [happly]
        rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
      have hR2 : TauCeti.rademacherSecondMoment eᵢ ≤ 1 := by
        rw [TauCeti.rademacherSecondMoment_def]
        refine Real.sqrt_le_one.2 (expect_le univ_nonempty fun ε _ ↦ ?_)
        nlinarith [norm_nonneg (∑ i : Fin (n + 1), ε i • eᵢ i), hsum_le ε]
      have htoLp : ‖WithLp.toLp 2 eᵢ‖ = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        rw [PiLp.norm_eq_of_L2]
        simp_rw [he_norm, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Real.sqrt_eq_rpow]
        norm_cast
      have hb := (TauCeti.hasCotype_iff.1 hcot_inf (n + 1) eᵢ).trans
        (mul_le_mul_of_nonneg_left hR2 C.coe_nonneg)
      rw [htoLp, mul_one] at hb
      simpa using hb
  norm_num at key

variable (𝕜) in
/-- **`c0SumL1 𝕜` is not topologically isomorphic to `C₀(ℕ, 𝕜)`**: their continuous duals have
incompatible Rademacher cotype (`(C₀(ℕ, 𝕜))^* ≃ ℓ¹` has cotype `2`, whereas `(c0SumL1 𝕜)^*` contains
isometric copies of `ℓ_∞^n` for every `n`). -/
theorem isEmpty_continuousLinearEquiv_c0SumL1_zeroAtInfty :
    IsEmpty (c0SumL1 𝕜 ≃L[𝕜] C₀(ℕ, 𝕜)) := by
  refine ⟨fun Φ ↦ ?_⟩
  let D := dualCongrOfCLE Φ.symm
  have hcot := (hasCotype_strongDual_zeroAtInfty (𝕜 := 𝕜)).of_continuousLinearEquiv D
  exact not_hasCotype_strongDual_c0SumL1 _ hcot

variable (𝕜) in
/-- **`c0SumL1 𝕜` is not topologically isomorphic to `c0SumL2 𝕜`**: `(c0SumL2 𝕜)^*` has
Rademacher cotype `2` (as an `ℓ¹`-direct sum of Hilbert spaces), whereas `(c0SumL1 𝕜)^*` fails
cotype `2`. -/
theorem isEmpty_continuousLinearEquiv_c0SumL1_c0SumL2 :
    IsEmpty (c0SumL1 𝕜 ≃L[𝕜] c0SumL2 𝕜) := by
  refine ⟨fun Φ ↦ ?_⟩
  let D := dualCongrOfCLE Φ.symm
  have hcot := (hasCotype_strongDual_c0SumL2 (𝕜 := 𝕜)).of_continuousLinearEquiv D
  exact not_hasCotype_strongDual_c0SumL1 _ hcot

end DualCotypeObstruction

/-! ### Section 2: `ℓ_∞^N` factorization lower bound and `c0SumL2 𝕜 ≇ C₀(ℕ, 𝕜)` -/

section L2NotC0

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Quantitative lower bound for factoring `id_{ℓ₂^n}` through `ℓ_∞^N`**: any continuous linear
factorization `A.comp B = id` of `EuclideanSpace 𝕜 (Fin n)` through `PiLp ∞ (fun _ : Fin N ↦ 𝕜)`
over `𝕜 ∈ {ℝ, ℂ}` satisfies `(n : ℝ) ≤ √3 * √(n : ℝ) * ‖A‖ * ‖B‖`. -/
theorem factorization_ell2_through_ellInfty_lower_bound {n N : ℕ}
    (B : EuclideanSpace 𝕜 (Fin n) →L[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜))
    (A : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] EuclideanSpace 𝕜 (Fin n))
    (hAB : A.comp B = ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    (n : ℝ) ≤ √3 * √(n : ℝ) * ‖A‖ * ‖B‖ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  let e : Fin n → EuclideanSpace 𝕜 (Fin n) :=
    fun k ↦ WithLp.toLp 2 (Pi.single (M := fun _ ↦ 𝕜) k 1)
  let δ : Fin N → PiLp ∞ (fun _ : Fin N ↦ 𝕜) :=
    fun j ↦ WithLp.toLp ∞ (Pi.single (M := fun _ ↦ 𝕜) j 1)
  have hδ_sum (z : PiLp ∞ (fun _ : Fin N ↦ 𝕜)) :
      z = ∑ j : Fin N, WithLp.ofLp z j • δ j := by
    ext j
    simp [δ, Pi.single_apply]
  have he_inner (k : Fin n) (v : EuclideanSpace 𝕜 (Fin n)) :
      ⟪e k, v⟫_𝕜 = WithLp.ofLp v k := by
    rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single k]
    · simp [e]
    · intro l _ hlk; simp [e, Pi.single_eq_of_ne hlk]
    · intro hk; exact (hk (mem_univ k)).elim
  have hparseval (v : EuclideanSpace 𝕜 (Fin n)) :
      ‖WithLp.toLp 2 (fun k : Fin n ↦ ⟪e k, v⟫_𝕜)‖ = ‖v‖ := by
    congr 1; ext k; exact he_inner k v
  have hu_norm (σ : Fin n → ℤˣ) :
      ‖((1 / √(n : ℝ) : ℝ) : 𝕜) • ∑ k : Fin n, σ k • e k‖ = 1 := by
    have hnorm_sum : ‖∑ k : Fin n, σ k • e k‖ = √(n : ℝ) := by
      have hvec : (∑ k : Fin n, σ k • e k) = WithLp.toLp 2 (fun k : Fin n ↦ (σ k : 𝕜)) := by
        ext l
        simp only [e, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Units.smul_def,
          ← Int.cast_smul_eq_zsmul 𝕜, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, mem_univ, ite_true]
      rw [hvec, PiLp.norm_eq_of_L2]
      have hsum_sq : (∑ k : Fin n, ‖(σ k : 𝕜)‖ ^ 2) = (n : ℝ) := by
        have h1 (k : Fin n) : ‖(σ k : 𝕜)‖ ^ 2 = 1 := by
          rcases Int.units_eq_one_or (σ k) with h | h <;> simp [h]
        simp [h1]
      rw [hsum_sq]
    have hsqrtn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn_pos)
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), hnorm_sum, one_div,
      inv_mul_cancel₀ hsqrtn_pos.ne']
  have hsum_A_le (σ : Fin n → ℤˣ) :
      ∑ j : Fin N, ‖∑ k : Fin n, (σ k : 𝕜) * ⟪e k, A (δ j)⟫_𝕜‖ ≤ √(n : ℝ) * ‖A‖ := by
    let uσ : EuclideanSpace 𝕜 (Fin n) :=
      ((1 / √(n : ℝ) : ℝ) : 𝕜) • ∑ k : Fin n, σ k • e k
    have hinner_u (j : Fin N) :
        ⟪uσ, A (δ j)⟫_𝕜 = ((1 / √(n : ℝ) : ℝ) : 𝕜) *
          ∑ k : Fin n, (σ k : 𝕜) * ⟪e k, A (δ j)⟫_𝕜 := by
      dsimp [uσ]
      rw [inner_smul_left, RCLike.conj_ofReal, sum_inner]
      refine congrArg (((1 / √(n : ℝ) : ℝ) : 𝕜) * ·) (sum_congr rfl fun k _ ↦ ?_)
      have hconj : starRingEnd 𝕜 (σ k : 𝕜) = (σ k : 𝕜) := by
        rcases Int.units_eq_one_or (σ k) with h | h <;> simp [h]
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, inner_smul_left, hconj]
    have hη_ex (j : Fin N) :
        ∃ η : 𝕜, ‖η‖ = 1 ∧ η * ⟪uσ, A (δ j)⟫_𝕜 = (‖⟪uσ, A (δ j)⟫_𝕜‖ : 𝕜) := by
      obtain ⟨η, hη, hmul⟩ := RCLike.exists_norm_eq_mul_self ⟪uσ, A (δ j)⟫_𝕜
      exact ⟨η, hη, hmul.symm⟩
    choose η hη_norm hη_mul using hη_ex
    let xσ : PiLp ∞ (fun _ : Fin N ↦ 𝕜) := ∑ j : Fin N, η j • δ j
    have hxσ_norm : ‖xσ‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]
      rcases isEmpty_or_nonempty (Fin N) with hN | hN
      · simp
      · refine ciSup_le fun l ↦ ?_
        change ‖(∑ j : Fin N, η j • δ j).ofLp l‖ ≤ 1
        have hcoord : (∑ j : Fin N, η j • δ j).ofLp l = η l := by
          simp only [δ, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
            Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]
        rw [hcoord, hη_norm l]
    have hbound_u : ∑ j : Fin N, ‖⟪uσ, A (δ j)⟫_𝕜‖ ≤ ‖A‖ := by
      have hsum_inner : ⟪uσ, A xσ⟫_𝕜 = ((∑ j : Fin N, ‖⟪uσ, A (δ j)⟫_𝕜‖ : ℝ) : 𝕜) := by
        have hxA : A xσ = ∑ j : Fin N, η j • A (δ j) := by
          dsimp [xσ]; rw [map_sum]; exact sum_congr rfl fun j _ ↦ map_smul A _ _
        rw [hxA, inner_sum]
        simp_rw [inner_smul_right, hη_mul]
        push_cast; rfl
      calc ∑ j : Fin N, ‖⟪uσ, A (δ j)⟫_𝕜‖
          = ‖((∑ j : Fin N, ‖⟪uσ, A (δ j)⟫_𝕜‖ : ℝ) : 𝕜)‖ := by
            rw [RCLike.norm_ofReal, abs_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
        _ = ‖⟪uσ, A xσ⟫_𝕜‖ := by rw [← hsum_inner]
        _ ≤ ‖uσ‖ * ‖A xσ‖ := norm_inner_le_norm uσ (A xσ)
        _ = ‖A xσ‖ := by rw [hu_norm σ, one_mul]
        _ ≤ ‖A‖ * ‖xσ‖ := A.le_opNorm xσ
        _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hxσ_norm (norm_nonneg A)
        _ = ‖A‖ := mul_one _
    have hsqrtn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn_pos)
    have hrewrite :
        ∑ j : Fin N, ‖∑ k : Fin n, (σ k : 𝕜) * ⟪e k, A (δ j)⟫_𝕜‖ =
          √(n : ℝ) * ∑ j : Fin N, ‖⟪uσ, A (δ j)⟫_𝕜‖ := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hinner_u j, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
        ← mul_assoc, one_div, mul_inv_cancel₀ hsqrtn_pos.ne', one_mul]
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left hbound_u hsqrtn_pos.le
  have hsum_A_norm : ∑ j : Fin N, ‖A (δ j)‖ ≤ √3 * √(n : ℝ) * ‖A‖ := by
    have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
    have hkhin (j : Fin N) : ‖A (δ j)‖ ≤
        √3 * TauCeti.rademacherMomentKhintchine 1 (fun k : Fin n ↦ ⟪e k, A (δ j)⟫_𝕜) := by
      have h1 := one_div_sqrt_three_mul_norm_toLp_two_le_rademacherMoment_one
        (fun k : Fin n ↦ ⟪e k, A (δ j)⟫_𝕜)
      rw [hparseval (A (δ j)), div_mul_eq_mul_div, one_mul, div_le_iff₀ hsqrt3_pos, mul_comm] at h1
      exact h1
    calc ∑ j : Fin N, ‖A (δ j)‖
        ≤ ∑ j : Fin N,
            √3 * TauCeti.rademacherMomentKhintchine 1 (fun k : Fin n ↦ ⟪e k, A (δ j)⟫_𝕜) :=
          sum_le_sum fun j _ ↦ hkhin j
      _ = √3 * 𝔼 σ : Fin n → ℤˣ, ∑ j : Fin N, ‖∑ k : Fin n, (σ k : 𝕜) * ⟪e k, A (δ j)⟫_𝕜‖ := by
          rw [← mul_sum]; congr 1
          have hrm (j : Fin N) :
              TauCeti.rademacherMomentKhintchine 1 (fun k : Fin n ↦ ⟪e k, A (δ j)⟫_𝕜) =
                𝔼 σ : Fin n → ℤˣ, ‖∑ k : Fin n, (σ k : 𝕜) * ⟪e k, A (δ j)⟫_𝕜‖ := by
            rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
            refine expect_congr rfl fun σ _ ↦ ?_
            rw [Real.rpow_one]
            refine congrArg norm (sum_congr rfl fun k _ ↦ ?_)
            rw [Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, smul_eq_mul]
          simp_rw [hrm, ← Finset.expect_sum_comm]
      _ ≤ √3 * 𝔼 σ : Fin n → ℤˣ, (√(n : ℝ) * ‖A‖) :=
          mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ ↦ hsum_A_le σ) hsqrt3_pos.le
      _ = √3 * √(n : ℝ) * ‖A‖ := by
          rw [expect_const univ_nonempty, mul_assoc]
  have hB_col (j : Fin N) :
      (∑ k : Fin n, ‖WithLp.ofLp (B (e k)) j‖ ^ 2) ^ (1 / 2 : ℝ) ≤ ‖B‖ := by
    let w : Fin n → 𝕜 := fun k ↦ starRingEnd 𝕜 (WithLp.ofLp (B (e k)) j)
    let v : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 w
    have hBv : WithLp.ofLp (B v) j = ((∑ k : Fin n, ‖WithLp.ofLp (B (e k)) j‖ ^ 2 : ℝ) : 𝕜) := by
      have hv : v = ∑ k : Fin n, w k • e k := by
        ext l
        simp only [v, e, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]
      rw [hv, map_sum]
      simp_rw [map_smul]
      have happly_sum :
          WithLp.ofLp (∑ k : Fin n, w k • B (e k)) j =
            ∑ k : Fin n, w k * WithLp.ofLp (B (e k)) j := by
        simp [Finset.sum_apply]
      rw [happly_sum]
      have hterm (k : Fin n) :
          w k * WithLp.ofLp (B (e k)) j = ((‖WithLp.ofLp (B (e k)) j‖ ^ 2 : ℝ) : 𝕜) := by
        dsimp [w]
        rw [RCLike.conj_mul]
        push_cast; rfl
      simp_rw [hterm]
      push_cast; rfl
    have hv_norm : ‖v‖ = (∑ k : Fin n, ‖WithLp.ofLp (B (e k)) j‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
      congr 1
      exact sum_congr rfl fun k _ ↦ by
        change ‖starRingEnd 𝕜 (WithLp.ofLp (B (e k)) j)‖ ^ 2 = _
        rw [RCLike.norm_conj]
    have hnorm_Bv : ∑ k : Fin n, ‖WithLp.ofLp (B (e k)) j‖ ^ 2 ≤ ‖B‖ * ‖v‖ := by
      calc ∑ k : Fin n, ‖WithLp.ofLp (B (e k)) j‖ ^ 2
          = ‖((∑ k : Fin n, ‖WithLp.ofLp (B (e k)) j‖ ^ 2 : ℝ) : 𝕜)‖ := by
            rw [RCLike.norm_ofReal, abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]
        _ = ‖WithLp.ofLp (B v) j‖ := by rw [← hBv]
        _ ≤ ‖B v‖ := PiLp.norm_apply_le (B v) j
        _ ≤ ‖B‖ * ‖v‖ := B.le_opNorm v
    rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
    · rw [← hv_norm, ← hv0]; exact norm_nonneg B
    · have hpow2 : ‖v‖ ^ 2 = ∑ k : Fin n, ‖WithLp.ofLp (B (e k)) j‖ ^ 2 := by
        rw [hv_norm, ← Real.rpow_two, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _),
          one_div_mul_cancel two_ne_zero, Real.rpow_one]
      rw [← hv_norm]
      exact le_of_mul_le_mul_right (by nlinarith [hpow2, hnorm_Bv]) hv_pos
  have htrace : (n : ℝ) ≤ ‖B‖ * ∑ j : Fin N, ‖A (δ j)‖ := by
    have htrace_eq :
        ((n : ℝ) : 𝕜) = ∑ j : Fin N, ∑ k : Fin n, WithLp.ofLp (B (e k)) j * ⟪e k, A (δ j)⟫_𝕜 := by
      have hid (k : Fin n) : ⟪e k, A (B (e k))⟫_𝕜 = 1 := by
        have hABk : A (B (e k)) = e k := DFunLike.congr_fun hAB (e k)
        rw [hABk, he_inner k (e k)]
        simp [e]
      have hexpand (k : Fin n) :
          ⟪e k, A (B (e k))⟫_𝕜 = ∑ j : Fin N, WithLp.ofLp (B (e k)) j * ⟪e k, A (δ j)⟫_𝕜 := by
        conv_lhs => rw [hδ_sum (B (e k)), map_sum]
        simp_rw [map_smul, inner_sum, inner_smul_right]
      calc ((n : ℝ) : 𝕜) = ∑ _k : Fin n, (1 : 𝕜) := by simp
        _ = ∑ k : Fin n, ⟪e k, A (B (e k))⟫_𝕜 := sum_congr rfl fun k _ ↦ (hid k).symm
        _ = ∑ k : Fin n, ∑ j : Fin N, WithLp.ofLp (B (e k)) j * ⟪e k, A (δ j)⟫_𝕜 :=
            sum_congr rfl fun k _ ↦ hexpand k
        _ = ∑ j : Fin N, ∑ k : Fin n, WithLp.ofLp (B (e k)) j * ⟪e k, A (δ j)⟫_𝕜 :=
            Finset.sum_comm
    calc (n : ℝ) = ‖((n : ℝ) : 𝕜)‖ := by simp
      _ = ‖∑ j : Fin N, ∑ k : Fin n, WithLp.ofLp (B (e k)) j * ⟪e k, A (δ j)⟫_𝕜‖ := by
          rw [htrace_eq]
      _ ≤ ∑ j : Fin N, ‖∑ k : Fin n, WithLp.ofLp (B (e k)) j * ⟪e k, A (δ j)⟫_𝕜‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin N, ‖B‖ * ‖A (δ j)‖ := sum_le_sum fun j _ ↦ by
          have hcs := Real.inner_le_Lp_mul_Lq (univ : Finset (Fin n))
            (fun k ↦ ‖WithLp.ofLp (B (e k)) j‖) (fun k ↦ ‖⟪e k, A (δ j)⟫_𝕜‖)
            Real.HolderConjugate.two_two
          have htri : ‖∑ k : Fin n, WithLp.ofLp (B (e k)) j * ⟪e k, A (δ j)⟫_𝕜‖ ≤
              ∑ k : Fin n, ‖WithLp.ofLp (B (e k)) j‖ * ‖⟪e k, A (δ j)⟫_𝕜‖ :=
            (norm_sum_le _ _).trans_eq (sum_congr rfl fun k _ ↦ norm_mul _ _)
          have hnormA :
              (∑ k : Fin n, ‖⟪e k, A (δ j)⟫_𝕜‖ ^ 2) ^ (1 / 2 : ℝ) = ‖A (δ j)‖ := by
            rw [← hparseval (A (δ j)), PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
          simp only [Real.rpow_two, abs_norm, one_div] at hnormA hcs
          have hB_col' : (∑ k : Fin n, ‖WithLp.ofLp (B (e k)) j‖ ^ 2) ^ (2 : ℝ)⁻¹ ≤ ‖B‖ := by
            simpa only [one_div] using hB_col j
          rw [hnormA] at hcs
          exact htri.trans (hcs.trans (mul_le_mul_of_nonneg_right hB_col' (norm_nonneg _)))
      _ = ‖B‖ * ∑ j : Fin N, ‖A (δ j)‖ := by rw [← mul_sum]
  calc (n : ℝ) ≤ ‖B‖ * ∑ j : Fin N, ‖A (δ j)‖ := htrace
    _ ≤ ‖B‖ * (√3 * √(n : ℝ) * ‖A‖) := mul_le_mul_of_nonneg_left hsum_A_norm (norm_nonneg B)
    _ = √3 * √(n : ℝ) * ‖A‖ * ‖B‖ := by ring

variable (𝕜) in
/-- **`c0SumL2 𝕜` is not topologically isomorphic to `C₀(ℕ, 𝕜)`**: any topological isomorphism
`Φ : c0SumL2 𝕜 ≃L[𝕜] C₀(ℕ, 𝕜)` factors `id_{ℓ₂^{n+1}}` through `ℓ_∞^N` via finite coordinate
cutoff with uniformly bounded factors, contradicting the `√(n + 1)` Khintchine lower bound. -/
theorem isEmpty_continuousLinearEquiv_c0SumL2_zeroAtInfty :
    IsEmpty (c0SumL2 𝕜 ≃L[𝕜] C₀(ℕ, 𝕜)) := by
  refine ⟨fun Φ0 ↦ ?_⟩
  let Φ : c0SumL2 𝕜 ≃L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) :=
    Φ0.trans (equivZeroAtInftyNat (𝕜 := 𝕜)).symm.toContinuousLinearEquiv
  let cPhi : ℝ := ‖(Φ : c0SumL2 𝕜 →L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜))‖
  let cPhiInv : ℝ := ‖(Φ.symm : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) →L[𝕜] c0SumL2 𝕜)‖
  let M : ℝ := 2 * cPhi * cPhiInv
  have hcPhi_pos : 0 < cPhi := by
    by_contra! hle
    have h0 : (Φ : c0SumL2 𝕜 →L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜)) = 0 :=
      norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
    have h1 : (1 : 𝕜) = 0 := by
      have hx := congrArg (fun f : c0SumL2 𝕜 ↦ WithLp.ofLp (f 0) 0)
        (Φ.symm_apply_apply
          (C0DirectSum.single (𝕜 := 𝕜) 0 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : 𝕜)))))
      have hΦ0 :
          Φ (C0DirectSum.single (𝕜 := 𝕜) 0 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : 𝕜)))) = 0 :=
        DFunLike.congr_fun h0 _
      rw [hΦ0, map_zero] at hx
      simpa using hx.symm
    exact one_ne_zero h1
  have hcPhiInv_pos : 0 < cPhiInv := by
    by_contra! hle
    have h0 : (Φ.symm : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) →L[𝕜] c0SumL2 𝕜) = 0 :=
      norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
    have h1 : (1 : 𝕜) = 0 := by
      have hx := congrArg (fun f : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) ↦ f 0)
        (Φ.apply_symm_apply (C0DirectSum.single (𝕜 := 𝕜) 0 (1 : 𝕜)))
      have hΦ0 : Φ.symm (C0DirectSum.single (𝕜 := 𝕜) 0 (1 : 𝕜)) = 0 :=
        DFunLike.congr_fun h0 _
      rw [hΦ0, map_zero] at hx
      simpa using hx.symm
    exact one_ne_zero h1
  let k0 : ℕ := Nat.floor ((√3 * M) ^ 2)
  let n : ℕ := k0 + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hn_gt : (√3 * M) ^ 2 < n := by
    simpa [n, k0, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((√3 * M) ^ 2)
  let X2 := fun m : ℕ ↦ PiLp 2 (fun _ : Fin (m + 1) ↦ 𝕜)
  let J : EuclideanSpace 𝕜 (Fin n) →L[𝕜] c0SumL2 𝕜 :=
    C0DirectSum.single (𝕜 := 𝕜) (X := X2) k0
  let R : c0SumL2 𝕜 →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    C0DirectSum.proj 𝕜 X2 k0
  have hRJ : R.comp J = ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    C0DirectSum.proj_comp_single_same (𝕜 := 𝕜) (X := X2) k0
  have hJ_norm : ‖J‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]; dsimp [J]
    exact le_of_eq (C0DirectSum.norm_single (𝕜 := 𝕜) (X := X2) k0 v)
  have hR_norm : ‖R‖ ≤ 1 :=
    C0DirectSum.norm_proj_le (𝕜 := 𝕜) (X := X2) k0
  let e : Fin n → EuclideanSpace 𝕜 (Fin n) :=
    fun k ↦ WithLp.toLp 2 (Pi.single (M := fun _ ↦ 𝕜) k 1)
  let δ : ℝ := 1 / (2 * (n : ℝ) * cPhiInv)
  have hδ_pos : 0 < δ := by positivity
  have htend (k : Fin n) :
      ∃ s : Finset ℕ, ∀ t : Finset ℕ, s ⊆ t →
        ‖C0DirectSum.projFinset 𝕜 (fun _ : ℕ ↦ 𝕜) t (Φ (J (e k))) - Φ (J (e k))‖ < δ := by
    have ht := Metric.tendsto_nhds.1 (C0DirectSum.tendsto_projFinset (Φ (J (e k)))) δ hδ_pos
    simpa only [eventually_atTop, dist_eq_norm] using ht
  choose sk hsk using htend
  let S : Finset ℕ := Finset.univ.biUnion sk
  let N : ℕ := (S.sup id) + 1
  have hS_sub : S ⊆ Finset.range N := fun m hm ↦ Finset.mem_range.2 <| by
    have hm_le : m ≤ S.sup id := Finset.le_sup (f := id) hm
    omega
  have happrox (k : Fin n) :
      ‖C0DirectSum.projFinset 𝕜 (fun _ : ℕ ↦ 𝕜) (Finset.range N) (Φ (J (e k))) - Φ (J (e k))‖ <
        δ :=
    hsk k (Finset.range N) ((Finset.subset_biUnion_of_mem sk (mem_univ k)).trans hS_sub)
  let PN := C0DirectSum.projFinset 𝕜 (fun _ : ℕ ↦ 𝕜) (Finset.range N)
  let ePref := C0DirectSum.finPrefixEquiv (𝕜 := 𝕜) (fun _ : ℕ ↦ 𝕜) N
  let Pto : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜) :=
    ePref.toLinearIsometry.toContinuousLinearMap.comp
      (PN.codRestrict (LinearMap.range PN.toLinearMap) fun x ↦ ⟨x, rfl⟩)
  let incl : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) :=
    (LinearMap.range PN.toLinearMap).subtypeL.comp
      ePref.symm.toLinearIsometry.toContinuousLinearMap
  have hPN_eq : incl.comp Pto = PN := by
    ext x m
    dsimp [incl, Pto]
    change (ePref.symm (ePref ⟨PN x, ⟨x, rfl⟩⟩)).1 m = PN x m
    simp
  have hPto_norm : ‖Pto‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; dsimp [Pto]
    change ‖ePref ⟨PN x, ⟨x, rfl⟩⟩‖ ≤ ‖x‖
    rw [ePref.norm_map]
    change ‖PN x‖ ≤ ‖x‖
    exact (PN.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x)
      (C0DirectSum.norm_projFinset_le (Finset.range N)))
  have hincl_norm : ‖incl‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]; dsimp [incl]
    change ‖(ePref.symm z : LinearMap.range PN.toLinearMap)‖ ≤ ‖z‖
    exact le_of_eq (ePref.symm.norm_map z)
  let B0 : EuclideanSpace 𝕜 (Fin n) →L[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜) :=
    Pto.comp ((Φ : c0SumL2 𝕜 →L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜)).comp J)
  let A0 : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    R.comp ((Φ.symm : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) →L[𝕜] c0SumL2 𝕜).comp incl)
  have hB0_norm : ‖B0‖ ≤ cPhi := by
    calc ‖B0‖ ≤ ‖Pto‖ * ‖(Φ : c0SumL2 𝕜 →L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜)).comp J‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (cPhi * ‖J‖) := mul_le_mul hPto_norm (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) zero_le_one
      _ ≤ 1 * (cPhi * 1) := by gcongr
      _ = cPhi := by ring
  have hA0_norm : ‖A0‖ ≤ cPhiInv := by
    calc ‖A0‖ ≤ ‖R‖ * ‖(Φ.symm : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) →L[𝕜] c0SumL2 𝕜).comp incl‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (cPhiInv * ‖incl‖) := mul_le_mul hR_norm (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) zero_le_one
      _ ≤ 1 * (cPhiInv * 1) := by gcongr
      _ = cPhiInv := by ring
  let T : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) := A0.comp B0
  have hT_close : ‖ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n)) - T‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hv_sum : v = ∑ k : Fin n, WithLp.ofLp v k • e k := by
      ext l
      simp only [e, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]
    have hdiff_k (k : Fin n) : ‖e k - T (e k)‖ ≤ cPhiInv * δ := by
      have hid_k : e k = R (Φ.symm (Φ (J (e k)))) := by
        rw [Φ.symm_apply_apply]
        exact (DFunLike.congr_fun hRJ (e k)).symm
      have hTk : T (e k) = R (Φ.symm (PN (Φ (J (e k))))) := by
        dsimp [T, A0, B0]
        change R (Φ.symm (incl (Pto (Φ (J (e k)))))) = R (Φ.symm (PN (Φ (J (e k)))))
        rw [← ContinuousLinearMap.comp_apply incl Pto, hPN_eq]
      have hsub_eq : e k - T (e k) = R (Φ.symm (Φ (J (e k)) - PN (Φ (J (e k))))) := by
        rw [map_sub, map_sub, ← hid_k, ← hTk]
      rw [hsub_eq]
      calc ‖R (Φ.symm (Φ (J (e k)) - PN (Φ (J (e k)))))‖
          ≤ ‖R‖ * ‖Φ.symm (Φ (J (e k)) - PN (Φ (J (e k))))‖ := R.le_opNorm _
        _ ≤ 1 * (cPhiInv * ‖Φ (J (e k)) - PN (Φ (J (e k)))‖) := by
            gcongr
            exact (Φ.symm : C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) →L[𝕜] c0SumL2 𝕜).le_opNorm _
        _ = cPhiInv * ‖PN (Φ (J (e k))) - Φ (J (e k))‖ := by rw [one_mul, norm_sub_rev]
        _ ≤ cPhiInv * δ := mul_le_mul_of_nonneg_left (happrox k).le (norm_nonneg _)
    have hcoord (k : Fin n) : ‖WithLp.ofLp v k‖ ≤ ‖v‖ := PiLp.norm_apply_le v k
    have hdiff_v :
        (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n)) - T) v =
          ∑ k : Fin n, WithLp.ofLp v k • (e k - T (e k)) := by
      change v - T v = ∑ k : Fin n, WithLp.ofLp v k • (e k - T (e k))
      have hTv : T v = ∑ k : Fin n, WithLp.ofLp v k • T (e k) := by
        conv_lhs => rw [hv_sum, map_sum]
        exact sum_congr rfl fun k _ ↦ map_smul T _ _
      rw [hTv]
      conv_lhs => arg 1; rw [hv_sum]
      rw [← Finset.sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
    rw [hdiff_v]
    calc ‖∑ k : Fin n, WithLp.ofLp v k • (e k - T (e k))‖
        ≤ ∑ k : Fin n, ‖WithLp.ofLp v k • (e k - T (e k))‖ := norm_sum_le _ _
      _ = ∑ k : Fin n, ‖WithLp.ofLp v k‖ * ‖e k - T (e k)‖ := by simp_rw [norm_smul]
      _ ≤ ∑ k : Fin n, ‖v‖ * (cPhiInv * δ) :=
          sum_le_sum fun k _ ↦ mul_le_mul (hcoord k) (hdiff_k k) (norm_nonneg _) (norm_nonneg v)
      _ = (n : ℝ) * (cPhiInv * δ) * ‖v‖ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = (1 / 2 : ℝ) * ‖v‖ := by
          dsimp [δ]; field_simp [hcPhiInv_pos.ne', (Nat.cast_pos.2 hn_pos).ne']
  have hT_close' : ‖(1 : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) - T‖ ≤ 1 / 2 :=
    hT_close
  have hT_lt : ‖(1 : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) - T‖ < 1 :=
    lt_of_le_of_lt hT_close' (by norm_num)
  let Sinv : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    ∑' i : ℕ, (1 - T) ^ i
  let A : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →L[𝕜] EuclideanSpace 𝕜 (Fin n) := Sinv.comp A0
  have hAB : A.comp B0 = ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin n)) := by
    change (Sinv.comp A0).comp B0 = 1
    rw [ContinuousLinearMap.comp_assoc]
    change Sinv * T = 1
    have hmul := geom_series_mul_neg (1 - T) hT_lt
    simpa only [Sinv, sub_sub_cancel] using hmul
  have hSinv_norm : ‖Sinv‖ ≤ 2 := by
    have hp_le (i : ℕ) : ‖(1 - T) ^ i‖ ≤ ‖1 - T‖ ^ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · exact norm_pow_le' (1 - T) hi
    have hnorm_sum : ‖Sinv‖ ≤ ∑' i : ℕ, ‖1 - T‖ ^ i := by
      refine (norm_tsum_le_tsum_norm ?_).trans
        (Summable.tsum_le_tsum hp_le ?_ ?_)
      · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hp_le
          (summable_geometric_of_lt_one (norm_nonneg _) hT_lt)
      · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hp_le
          (summable_geometric_of_lt_one (norm_nonneg _) hT_lt)
      · exact summable_geometric_of_lt_one (norm_nonneg _) hT_lt
    have hgeom_bound : ∑' i : ℕ, ‖1 - T‖ ^ i ≤ 2 := by
      rw [tsum_geometric_of_lt_one (norm_nonneg _) hT_lt]
      have h12 : (1 / 2 : ℝ) ≤ 1 - ‖1 - T‖ := by linarith [hT_close']
      calc (1 - ‖1 - T‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h12
        _ = 2 := by norm_num
    exact hnorm_sum.trans hgeom_bound
  have hA_norm : ‖A‖ ≤ 2 * cPhiInv := by
    calc ‖A‖ ≤ ‖Sinv‖ * ‖A0‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * cPhiInv := mul_le_mul hSinv_norm hA0_norm (norm_nonneg _) (by norm_num)
  have hlow := factorization_ell2_through_ellInfty_lower_bound B0 A hAB
  have hle_M : (n : ℝ) ≤ √3 * √(n : ℝ) * M := by
    calc (n : ℝ) ≤ √3 * √(n : ℝ) * ‖A‖ * ‖B0‖ := hlow
      _ ≤ √3 * √(n : ℝ) * (2 * cPhiInv) * cPhi := by
          gcongr
      _ = √3 * √(n : ℝ) * M := by dsimp [M]; ring
  have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn_pos)
  have h1 : √(n : ℝ) ≤ √3 * M := by
    refine le_of_mul_le_mul_left ?_ hsqrtn_pos
    calc √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      _ ≤ √3 * √(n : ℝ) * M := hle_M
      _ = √(n : ℝ) * (√3 * M) := by ring
  have h2 : (n : ℝ) ≤ (√3 * M) ^ 2 := by
    have := pow_le_pow_left₀ hsqrtn_pos.le h1 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at this
  linarith

end L2NotC0

end PaperLib.NormedSpace

end
