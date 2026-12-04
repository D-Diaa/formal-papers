module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.VoronoiCardinal
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Polyharmonic Spline Sobolev--Taylor Remainder and Inverse Error Bounds

Scale-invariant local $L^\infty$ and $\Delta^\alpha$ error bounds for odd-order polyharmonic spline
(PHS) interpolants on open domains $\Omega \subseteq \mathbb{R}^d$ in
$W^{r+1, \infty}(\Omega) \cap C^r(\Omega)$, with homothetic $C^{2\alpha}$ inverse inequalities and
reduced-augmentation ($m < 2\alpha$) two-seminorm bounds.
-/

public section

open Set Filter Function MeasureTheory TopologicalSpace Laplacian InnerProductSpace
open scoped InnerProductSpace Topology Convolution ENNReal ContDiff Matrix

namespace RadialBasis

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Iterated Laplacian Multilinear Bound and Polynomial Annihilation -/

private lemma norm_traceL_le (d : ℕ) :
    ‖(TauCeti.traceL : (Euc d →L[ℝ] Euc d →L[ℝ] ℝ) →L[ℝ] ℝ)‖ ≤ d := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) fun H ↦ ?_
  let b := stdOrthonormalBasis ℝ (Euc d)
  have h1 (i) : ‖H (b i) (b i)‖ ≤ ‖H‖ := by simpa [b.norm_eq_one i] using H.le_opNorm₂ (b i) (b i)
  rw [TauCeti.traceL_apply]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h1 i)).trans_eq (by simp [Euc])

private lemma fderiv_lap_le {d m : ℕ} {f : Euc d → ℝ} {x : Euc d}
    (hf : ContDiffAt ℝ (m + 2 : ℕ) f x) :
    ‖iteratedFDeriv ℝ m (Δ f) x‖ ≤ (d : ℝ) * ‖iteratedFDeriv ℝ (m + 2) f x‖ := by
  have hf' : ContDiffAt ℝ (((m : WithTop ℕ∞) + 1) + 1) f x := by convert hf using 2; push_cast; ring
  have hD2 := (hf'.fderiv_right le_rfl).fderiv_right (m := (m : ℕ)) le_rfl
  let tr : (Euc d →L[ℝ] Euc d →L[ℝ] ℝ) →L[ℝ] ℝ := TauCeti.traceL
  rw [show Δ f = tr ∘ fderiv ℝ (fderiv ℝ f) from funext (TauCeti.laplacian_eq_traceL f),
    tr.iteratedFDeriv_comp_left hD2 (mod_cast le_rfl)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le (𝕜 := ℝ) tr _).trans ?_
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_right (norm_traceL_le d) (norm_nonneg _)

private lemma fderiv_iterLap_le {d : ℕ} :
    ∀ (α m : ℕ) {f : Euc d → ℝ} {x : Euc d}, ContDiffAt ℝ (m + 2 * α : ℕ) f x →
      ‖iteratedFDeriv ℝ m (iteratedLaplacian α f) x‖ ≤
        (d : ℝ) ^ α * ‖iteratedFDeriv ℝ (m + 2 * α) f x‖
  | 0, _, _, _, _ => by simp
  | α + 1, m, _, _, hf => by
    have heq : (m + 2 * α) + 2 = m + 2 * (α + 1) := by omega
    have hcast : (((m + 2 * α : ℕ) : WithTop ℕ∞) + 2) ≤ (m + 2 * (α + 1) : ℕ) := by
      rw [← heq, Nat.cast_add]; rfl
    rw [iteratedLaplacian_succ']
    refine (fderiv_iterLap_le α m (hf.laplacian hcast)).trans
      ((mul_le_mul_of_nonneg_left (fderiv_lap_le
        (hf.of_le (by exact_mod_cast heq.le))) (by positivity)).trans_eq ?_)
    rw [heq, pow_succ]; ring

/-- **Pointwise multilinear norm bound for the iterated Laplacian**. -/
theorem abs_iteratedLaplacian_le_norm_iteratedFDeriv {d α : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (2 * α : ℕ) f x) :
    |iteratedLaplacian α f x| ≤ (d : ℝ) ^ α * ‖iteratedFDeriv ℝ (2 * α) f x‖ := by
  have h := fderiv_iterLap_le α 0 (by simpa using hf)
  rwa [Nat.zero_add, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h

private lemma fderiv_monomial (d : ℕ) (β : Fin d → ℕ) (x v : Euc d) :
    fderiv ℝ (euclideanMonomial d β) x v =
      ∑ i : Fin d, ((β i : ℝ) * v i) * euclideanMonomial d (Function.update β i (β i - 1)) x := by
  have hd : HasFDerivAt (euclideanMonomial d β) (∑ i : Fin d, (∏ j ∈ Finset.univ.erase i,
      (x j) ^ (β j)) • (((β i : ℕ) • (x i) ^ (β i - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
    HasFDerivAt.finsetProd fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.pow (β i)
  rw [hd.fderiv]
  simp only [sum_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, euclideanMonomial_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : ∏ j ∈ Finset.univ.erase i, x j ^ Function.update β i (β i - 1) j =
      ∏ j ∈ Finset.univ.erase i, x j ^ β j :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, hprod,
    show (EuclideanSpace.proj (𝕜 := ℝ) i) v = v i from rfl]; ring

private lemma fderiv_mem_zero {d : ℕ} {p : Euc d → ℝ}
    (hp : p ∈ euclideanPolySubspace d 0) (v : Euc d) : (fun x ↦ fderiv ℝ p x v) = 0 := by
  have hc : p = fun _ ↦ p 0 := by
    induction hp using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨β, rfl⟩ := hu
      have hβ : β.1 = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans β.2)
      ext x; simp [hβ]
    | zero => rfl
    | add _ _ _ _ hu hw => ext x; simp [Pi.add_apply, congrFun hu x, congrFun hw x]
    | smul _ _ _ hu => ext x; simp [Pi.smul_apply, congrFun hu x]
  ext x; rw [hc]; simp

private lemma fderiv_mem_succ {d deg : ℕ} {p : Euc d → ℝ}
    (hp : p ∈ euclideanPolySubspace d (deg + 1)) (v : Euc d) :
    (fun x ↦ fderiv ℝ p x v) ∈ euclideanPolySubspace d deg := by
  induction hp using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨β, rfl⟩ := hu
    rw [show (fun x ↦ fderiv ℝ (euclideanMonomial d β.1) x v) = ∑ i : Fin d,
        ((β.1 i : ℝ) * v i) • euclideanMonomial d (Function.update β.1 i (β.1 i - 1)) from
      funext fun x ↦ by simp [fderiv_monomial, Finset.sum_apply]]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos (β.1 i) with h0 | hpos
    · simp [h0]
    · refine Submodule.smul_mem _ _ (euclideanMonomial_mem_euclideanPolySubspace ?_)
      have h1 := (Finset.add_sum_erase Finset.univ β.1 (Finset.mem_univ i)).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
      have hβ := β.2; omega
  | zero => simp only [fderiv_zero]; exact Submodule.zero_mem _
  | add u w hu_m hw_m hu hw =>
    have hdu := (contDiff_of_mem_euclideanPolySubspace hu_m 1).differentiable one_ne_zero
    have hdw := (contDiff_of_mem_euclideanPolySubspace hw_m 1).differentiable one_ne_zero
    rw [show (fun x ↦ fderiv ℝ (u + w) x v) = (fun x ↦ fderiv ℝ u x v) + fun x ↦ fderiv ℝ w x v
      from funext fun x ↦ by simp [fderiv_add (hdu x) (hdw x)]]
    exact Submodule.add_mem _ hu hw
  | smul c u hu_m hu =>
    have hdu := (contDiff_of_mem_euclideanPolySubspace hu_m 1).differentiable one_ne_zero
    rw [show (fun x ↦ fderiv ℝ (c • u) x v) = c • fun x ↦ fderiv ℝ u x v from
      funext fun x ↦ by simp [fderiv_const_smul (hdu x)]]
    exact Submodule.smul_mem _ c hu

/-- **Iterated Laplacian annihilation of polynomials** of degree $< 2\alpha$. -/
theorem iteratedLaplacian_eq_zero_of_mem_euclideanPolySubspace {d deg α : ℕ} (hdeg : deg < 2 * α)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg) :
    iteratedLaplacian α p = 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hlap {q : ℕ} {w : Euc d → ℝ} (hw : w ∈ euclideanPolySubspace d q) (x : Euc d) :
      Δ w x = ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i) :=
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (((contDiff_of_mem_euclideanPolySubspace hw 2
      ).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
  induction α generalizing deg p with
  | zero => omega
  | succ α ih =>
    rw [iteratedLaplacian_succ']
    by_cases h2 : deg < 2
    · have hp1 := monotone_euclideanPolySubspace d (by omega : deg ≤ 0 + 1) hp
      have hΔ0 : Δ p = 0 := funext fun x ↦ by
        rw [hlap hp1 x, Pi.zero_apply]; exact Finset.sum_eq_zero fun i _ ↦
          congrFun (fderiv_mem_zero (fderiv_mem_succ hp1 (b i)) (b i)) x
      rw [hΔ0, iteratedLaplacian_zero_fun]
    · obtain ⟨m, rfl⟩ : ∃ m, deg = m + 2 := ⟨deg - 2, by omega⟩
      refine ih (deg := m) (by omega) ?_
      rw [show Δ p = ∑ i : Fin d, fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ p y (b i)) x (b i) from
        funext fun x ↦ by rw [hlap hp x, Finset.sum_apply]]
      exact Submodule.sum_mem _ fun i _ ↦ fderiv_mem_succ
        (fderiv_mem_succ (deg := m + 1) hp (b i)) (b i)

/-! ### 2. Homothetic Finite-Dimensional $C^{2\alpha}$ Inverse Inequality -/

private lemma iterLap_homothety {d α : ℕ} (c : ℝ) (x_c : Euc d) (f : Euc d → ℝ)
    (y : Euc d) : iteratedLaplacian α (fun z ↦ f (x_c + c • z)) y =
      c ^ (2 * α) * iteratedLaplacian α f (x_c + c • y) := by
  have h1 := congrFun (iteratedLaplacian_comp_smul_right α c (fun z ↦ f (z + x_c))) y
  have h2 := congrFun (iteratedLaplacian_comp_add_right α f x_c) (c • y)
  simpa [add_comm x_c, smul_eq_mul] using h1.trans (congrArg (c ^ (2 * α) • ·) h2)

/-- **Homothetic finite-dimensional $C^{2\alpha}$ inverse inequality** on compact regular
$\widehat{K} \subseteq \overline{\mathrm{int}(\widehat{K})}$. -/
theorem exists_homothetic_iteratedLaplacian_inverse_ineq {d α : ℕ}
    {KHat : Set (EuclideanSpace ℝ (Fin d))} (hK_compact : IsCompact KHat)
    (hK_nonempty : KHat.Nonempty) (hK_reg : KHat ⊆ closure (interior KHat))
    {VHat : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} [FiniteDimensional ℝ VHat]
    (hV_smooth : ∀ v ∈ VHat, ContDiff ℝ (2 * α : ℕ) v) :
    ∃ C_inv : ℝ, 0 ≤ C_inv ∧ ∀ (x_c : EuclideanSpace ℝ (Fin d)) {h : ℝ}, h ≠ 0 →
      ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, (fun y ↦ v (x_c + h • y)) ∈ VHat →
        ∀ {M : ℝ}, 0 ≤ M → (∀ x ∈ (fun y ↦ x_c + h • y) '' KHat, |v x| ≤ M) →
          ∀ x ∈ (fun y ↦ x_c + h • y) '' KHat,
            |iteratedLaplacian α v x| ≤ C_inv * |h| ^ (-(2 * α : ℤ)) * M := by
  have : CompactSpace KHat := isCompact_iff_compactSpace.mp hK_compact
  let res : VHat →ₗ[ℝ] C(KHat, ℝ) :=
    { toFun := fun w ↦ ⟨fun y ↦ w.1 y.1, (hV_smooth w.1 w.2).continuous.comp continuous_subtype_val⟩
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
  let lapRes : VHat →ₗ[ℝ] C(KHat, ℝ) :=
    { toFun := fun w ↦ ⟨fun y ↦ iteratedLaplacian α w.1 y.1,
        ((hV_smooth w.1 w.2).iteratedLaplacian (k := 0) (by simp)).continuous.comp
          continuous_subtype_val⟩
      map_add' := fun w₁ w₂ ↦ by ext y; exact (iteratedLaplacian_add_nhds
        (hV_smooth w₁.1 w₁.2).contDiffAt (hV_smooth w₂.1 w₂.2).contDiffAt).eq_of_nhds
      map_smul' := fun c w ↦ by ext y; exact (iteratedLaplacian_smul_nhds c
        (hV_smooth w.1 w.2).contDiffAt).eq_of_nhds }
  have hker : LinearMap.ker res ≤ LinearMap.ker lapRes := fun w hw ↦ by
    rw [LinearMap.mem_ker] at hw ⊢
    have hvan : interior KHat ⊆ {z | iteratedLaplacian α w.1 z = 0} := fun z hz ↦ by
      have hnhds : w.1 =ᶠ[𝓝 z] 0 := by
        filter_upwards [isOpen_interior.mem_nhds hz] with u hu
          using ContinuousMap.congr_fun hw ⟨u, interior_subset hu⟩
      simpa using (iteratedLaplacian_congr_nhds α hnhds).eq_of_nhds
    ext y; exact hK_reg.trans (closure_minimal hvan (isClosed_eq
      ((hV_smooth w.1 w.2).iteratedLaplacian (k := 0) (by simp)).continuous continuous_const)) y.2
  let e := res.quotKerEquivRange
  let T : LinearMap.range res →L[ℝ] C(KHat, ℝ) :=
    (((LinearMap.ker res).liftQ lapRes hker).comp e.symm.toLinearMap).toContinuousLinearMap
  have hT (w : VHat) : T (res.rangeRestrict w) = lapRes w := by
    have he : e.symm (res.rangeRestrict w) = Submodule.Quotient.mk w := e.symm_apply_eq.mpr rfl
    simp [T, he]
  refine ⟨‖T‖, norm_nonneg T, fun x_c {h} hh {v} hvHat {M} hM0 hM x hx ↦ ?_⟩
  rcases hx with ⟨y₀, hy₀, rfl⟩; let w : VHat := ⟨fun y ↦ v (x_c + h • y), hvHat⟩
  obtain ⟨ym, hym, hmax⟩ := hK_compact.exists_isMaxOn hK_nonempty
    (continuous_abs.comp (hV_smooth w.1 w.2).continuous).continuousOn
  have hw_norm : ‖res.rangeRestrict w‖ ≤ M := (ContinuousMap.norm_le (res w) hM0).mpr fun y ↦ by
    simpa [res, Real.norm_eq_abs] using (hmax y.2).trans (hM (x_c + h • ym) ⟨ym, hym, rfl⟩)
  have hlap_hat : |iteratedLaplacian α w.1 y₀| ≤ ‖T‖ * M :=
    ((lapRes w).norm_coe_le_norm ⟨y₀, hy₀⟩).trans <| by
      rw [← hT w]; exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg T))
  have hpos : 0 < |h| ^ (2 * α) := pow_pos (abs_pos.mpr hh) (2 * α)
  rw [show iteratedLaplacian α w.1 y₀ = h ^ (2 * α) * iteratedLaplacian α v (x_c + h • y₀) from
    iterLap_homothety h x_c v y₀, abs_mul, abs_pow] at hlap_hat
  rw [show (-(2 * α : ℤ)) = -((2 * α : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
    ← inv_mul_cancel_left₀ hpos.ne' |iteratedLaplacian α v (x_c + h • y₀)|]
  exact (mul_le_mul_of_nonneg_left hlap_hat (inv_nonneg.mpr hpos.le)).trans_eq (by ring)

/-! ### 3. Sobolev $W^{r+1, \infty}(\Omega) \cap C^r(\Omega)$ Lipschitz Derivatives & Taylor Poly -/

section DropOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- Iterated order-dropping projection $W^{k, p}(\Omega) \to W^{m, p}(\Omega)$ ($m \le k$). -/
@[expose]
noncomputable def wkpDropOrder : ∀ {m k : ℕ}, m ≤ k → TauCeti.Wkp μ Ω p k → TauCeti.Wkp μ Ω p m
  | _, 0, hmk, u => Nat.eq_zero_of_le_zero hmk ▸ u
  | m, k + 1, hmk, u =>
    if h : m = k + 1 then h ▸ u
    else wkpDropOrder (Nat.le_of_lt_succ (lt_of_le_of_ne hmk h)) (TauCeti.Wkp.lowerOrder k u)

/-- `wkpDropOrder` preserves the recorded $L^p(\Omega)$ value component. -/
@[simp, grind =] theorem value_wkpDropOrder {m k : ℕ} (hmk : m ≤ k) (u : TauCeti.Wkp μ Ω p k) :
    TauCeti.Wkp.value m (wkpDropOrder hmk u) = TauCeti.Wkp.value k u := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hmk; simp [wkpDropOrder]
  | succ k ih =>
    by_cases h : m = k + 1
    · subst h; simp [wkpDropOrder]
    · simp only [wkpDropOrder, h, ↓reduceDIte]; rw [ih, ← TauCeti.Wkp.value_succ]

/-- At equal Sobolev orders, `wkpDropOrder` is the identity map. -/
@[simp, grind =] theorem wkpDropOrder_rfl {k : ℕ} (u : TauCeti.Wkp μ Ω p k) :
    wkpDropOrder (le_rfl : k ≤ k) u = u := by cases k <;> simp [wkpDropOrder]

end DropOrder

private lemma gradChain_comp_add {d : ℕ} (f : Euc d → ℝ) (a : Euc d) :
    ∀ j : ℕ, TauCeti.iteratedGradientChain (fun z ↦ f (z + a)) j =
      fun z ↦ TauCeti.iteratedGradientChain f j (z + a)
  | 0 => by ext z : 1; simp [TauCeti.iteratedGradientChain_zero, gradient, fderiv_comp_add_right]
  | j + 1 => by ext z : 1; simp [TauCeti.iteratedGradientChain_succ,
      gradChain_comp_add f a j, fderiv_comp_add_right]

/-- **Sharp convex-domain Lipschitz derivative bound** in $W^{r+1, \infty}(\Omega) \cap
C^r(\Omega)$. -/
theorem norm_iteratedFDeriv_sub_le_of_wkp_top {d r : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.Wkp volume Ω ⊤ (r + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ (r : ℕ) f Ω)
    (hu : (TauCeti.Wkp.value (r + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Convex ℝ s)
    (hsΩ : s ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖iteratedFDeriv ℝ r f x - iteratedFDeriv ℝ r f y‖ ≤
      ‖TauCeti.Wkp.iteratedGradient r u‖ * ‖x - y‖ := by
  cases r with
  | zero =>
    let u₁ : TauCeti.W1p volume Ω ⊤ := u
    have hu₁ : (TauCeti.W1p.value u₁ : Euc d → ℝ) =ᵐ[volume.restrict Ω] f := by
      rwa [← TauCeti.Wkp.value_one u]
    have hlip := TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex u₁ hs hsΩ
    have heq := TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
      (TauCeti.W1p.hasWeakFDerivOn u₁).locallyIntegrableOn hu₁ hf.continuousOn
    have hdist := hlip.dist_le_mul x hx y hy
    rw [heq (hsΩ hx), heq (hsΩ hy), dist_eq_norm, dist_eq_norm] at hdist
    rwa [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, TauCeti.Wkp.iteratedGradient_zero]
  | succ k =>
    let u_low := TauCeti.Wkp.lowerOrder (k + 1) u
    have hu_low : (TauCeti.Wkp.value (k + 1) u_low : Euc d → ℝ) =ᵐ[volume.restrict Ω] f := by
      rwa [← TauCeti.Wkp.value_succ (k + 1) u]
    have hae := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn k u_low hf hu_low
    let U := TauCeti.Wkp.iteratedGradient (k + 1) u
    let g := (Ω : Set (Euc d)).indicator (TauCeti.iteratedGradientChain f k)
    let G := (Ω : Set (Euc d)).indicator (U : Euc d → _)
    have hg_lp : MemLp g ⊤ volume :=
      (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
        ((Lp.memLp (TauCeti.Wkp.iteratedGradient k u_low)).ae_eq hae)
    have hG_lp : MemLp G ⊤ volume :=
      (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 (Lp.memLp U)
    have hweak := ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient k u).congr_ae hae).indicator
    have hbound : ∀ᵐ z ∂volume, ‖G z‖ ≤ ‖U‖ := by
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (Lp.ae_norm_le_norm_top U)]
        with z hz; by_cases hzΩ : z ∈ Ω <;> [simpa [G, hzΩ] using hz hzΩ; simp [G, hzΩ]]
    have hc : ContinuousOn (TauCeti.iteratedGradientChain f k) Ω := fun z hz ↦
      ((TauCeti.contDiffAt_iteratedGradientChain (hf.contDiffAt (Ω.isOpen.mem_nhds hz)) k
        (m := 0) (by simp)).continuousAt).continuousWithinAt
    obtain ⟨δ, hδ, hδΩ⟩ := (TauCeti.isCompact_segment ℝ x y).exists_cthickening_subset_open
      Ω.isOpen ((hs.segment_subset hx hy).trans hsΩ)
    let ρ : ℕ → ContDiffBump (0 : Euc d) := ContDiffBump.shrinking hδ
    let convG (n : ℕ) := (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
    have hlim (z : Euc d) (hz : z ∈ Ω) :
        Tendsto (fun n ↦ convG n z) atTop (𝓝 (TauCeti.iteratedGradientChain f k z)) := by
      have hcont : ContinuousAt g z := (hc.continuousAt (Ω.isOpen.mem_nhds hz)).congr
        (EventuallyEq.symm ((Ω.isOpen.eventually_mem hz).mono fun _ ht ↦ indicator_of_mem ht _))
      simpa only [convG, g, indicator_of_mem hz] using ContDiffBump.convolution_tendsto_right
        (ContDiffBump.tendsto_rOut_shrinking hδ) (Eventually.of_forall fun _ ↦
          hg_lp.aestronglyMeasurable) (hcont.tendsto.comp tendsto_snd) (tendsto_const_nhds (x := z))
    have hle (n : ℕ) : dist (convG n x) (convG n y) ≤ ‖U‖ * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ ↦ (((ρ n).hasCompactSupport_normed.contDiff_convolution_left _
          (ρ n).contDiff_normed (hg_lp.locallyIntegrable le_top) (n := ⊤)).differentiable
            (by simp) z)) (fun z hz ↦ ?_) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
      have hsupp : ∀ w ∈ tsupport ((ρ n).normed volume), z - w ∈ Ω := fun w hw ↦ by
        rw [(ρ n).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right,
          ContDiffBump.rOut_shrinking] at hw
        refine hδΩ (Metric.mem_cthickening_of_dist_le _ z δ _ hz ?_)
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hw.trans (div_le_self hδ.le (by simp))
      dsimp only [convG]
      rw [← convolution_flip, hweak.fderiv_convolution_right (hg_lp.locallyIntegrable le_top)
        (hG_lp.locallyIntegrable le_top) _ (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed z
        hsupp, convolution_flip, convolution_def]
      refine (norm_integral_le_of_norm_le ((ρ n).integrable_normed.mul_const _) ?_).trans_eq
        (by rw [integral_mul_const, (ρ n).integral_normed, one_mul])
      filter_upwards [(volume.measurePreserving_sub_left z).quasiMeasurePreserving.ae hbound]
        with w hw
      simpa only [ContinuousLinearMap.lsmul_apply, norm_smul,
        Real.norm_of_nonneg ((ρ n).nonneg_normed w)] using
          mul_le_mul_of_nonneg_left hw ((ρ n).nonneg_normed w)
    have hchain := le_of_tendsto ((hlim x (hsΩ hx)).dist (hlim y (hsΩ hy)))
      (Eventually.of_forall hle)
    rw [dist_eq_norm, dist_eq_norm] at hchain
    let f_sh : Euc d → ℝ := fun z ↦ f (z + (y - x))
    have hfx := hf.contDiffAt (Ω.isOpen.mem_nhds (hsΩ hx))
    have hfy := hf.contDiffAt (Ω.isOpen.mem_nhds (hsΩ hy))
    have hsh_x : ContDiffAt ℝ (k + 1 : ℕ) f_sh x :=
      (show ContDiffAt ℝ (k + 1 : ℕ) f (x + (y - x)) by simpa using hfy).comp x
        (contDiffAt_id.add contDiffAt_const)
    have h1 : TauCeti.iteratedGradientChain f_sh k x = TauCeti.iteratedGradientChain f k y := by
      simpa [f_sh] using congrFun (gradChain_comp_add f (y - x) k) x
    have h2 : iteratedFDeriv ℝ (k + 1) f_sh x = iteratedFDeriv ℝ (k + 1) f y := by
      simpa [f_sh] using iteratedFDeriv_comp_add_right (k + 1) (y - x) x
    have hnorm := TauCeti.norm_iteratedGradientChain_sub k hfx hsh_x
    rw [h1, h2] at hnorm; rwa [hnorm] at hchain

/-- Multivariate Fréchet Taylor polynomial of degree `r` of `f` centered at `x_c`. -/
noncomputable def euclideanTaylorPoly (d r : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_c z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), ((j.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ j f x_c (fun _ ↦ z - x_c)

/-- Definitional formula for `RadialBasis.euclideanTaylorPoly`. -/
theorem euclideanTaylorPoly_def (d r : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_c z : EuclideanSpace ℝ (Fin d)) : euclideanTaylorPoly d r f x_c z =
      ∑ j ∈ Finset.range (r + 1),
        ((j.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ j f x_c (fun _ ↦ z - x_c) := by rfl

private lemma diag_mem_poly (d : ℕ) :
    ∀ (j : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Euc d) ℝ),
      (fun w ↦ M (fun _ ↦ w)) ∈ euclideanPolySubspace d j
  | 0, M => by
    rw [show (fun w : Euc d ↦ M (fun _ ↦ w)) = fun _ ↦ M 0 from
      funext fun _ ↦ congrArg M (Subsingleton.elim _ _)]
    exact const_mem_euclideanPolySubspace d 0 (M 0)
  | j + 1, M => by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hexp : (fun w : Euc d ↦ M (fun _ ↦ w)) = ∑ i : Fin d,
        euclideanMonomial d (Pi.single i 1) * fun w ↦ (M.curryLeft (b i)) (fun _ ↦ w) := by
      ext w; have hw : w = ∑ i : Fin d, w i • b i := by simpa [b] using (b.sum_repr w).symm
      rw [← show Fin.cons w (fun _ : Fin j ↦ w) = fun _ : Fin (j + 1) ↦ w from
        funext fun r ↦ Fin.cases rfl (fun _ ↦ rfl) r, ← M.curryLeft_apply]
      conv_lhs => arg 1; rw [hw]
      simp [map_sum, map_smul, sum_apply, Finset.sum_apply]
    rw [hexp]; exact Submodule.sum_mem _ fun i _ ↦
      monotone_euclideanPolySubspace d (a := 1 + j) (by omega) (mul_mem_euclideanPolySubspace
        (euclideanMonomial_mem_euclideanPolySubspace (by simp [Pi.single_apply]))
        (diag_mem_poly d j (M.curryLeft (b i))))

/-- `euclideanTaylorPoly d r f x_c` belongs to `euclideanPolySubspace d r`. -/
theorem euclideanTaylorPoly_mem_euclideanPolySubspace (d r : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_c : EuclideanSpace ℝ (Fin d)) :
    euclideanTaylorPoly d r f x_c ∈ euclideanPolySubspace d r := by
  rw [show euclideanTaylorPoly d r f x_c = ∑ j ∈ Finset.range (r + 1),
      ((j.factorial : ℝ)⁻¹) • (fun z ↦ iteratedFDeriv ℝ j f x_c (fun _ ↦ z - x_c)) by
    ext z; simp [euclideanTaylorPoly_def, Finset.sum_apply]]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
    (monotone_euclideanPolySubspace d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ?_)
  simpa [sub_eq_add_neg] using comp_linearMap_add_mem_euclideanPolySubspace
    (diag_mem_poly d j (iteratedFDeriv ℝ j f x_c)) LinearMap.id (-x_c)

universe u

section FrechetTaylorAux
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def taylorAux (r : ℕ) (g : E → F) (x_c z : E) : F :=
  ∑ j ∈ Finset.range (r + 1), (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j g x_c (fun _ ↦ z - x_c)

private lemma iterFDeriv_right' {n : ℕ} (g : E → F) (x : E) (m : Fin (n + 1) → E) :
    iteratedFDeriv ℝ (n + 1) g x m = iteratedFDeriv ℝ n (fderiv ℝ g) x (Fin.init m) (m (.last n)) :=
  iteratedFDeriv_succ_apply_right m

private lemma fderiv_snd_swap {n : ℕ} {g : E → F} {x_c : E}
    (hg : ContDiffAt ℝ (n + 2 : ℕ) g x_c) (m : Fin n → E) (v u : E) :
    iteratedFDeriv ℝ n (fderiv ℝ (fderiv ℝ g)) x_c m v u =
      iteratedFDeriv ℝ n (fderiv ℝ (fderiv ℝ g)) x_c m u v := by
  let ev (a b : E) : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
    (ContinuousLinearMap.apply ℝ F b).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) a)
  have hg2 : ContDiffAt ℝ (2 : ℕ) g x_c := hg.of_le (by exact_mod_cast Nat.le_add_left 2 n)
  have hev : (ev v u ∘ fderiv ℝ (fderiv ℝ g)) =ᶠ[𝓝 x_c] (ev u v ∘ fderiv ℝ (fderiv ℝ g)) := by
    filter_upwards [hg2.eventually (by simp)] with y hy using hy.isSymmSndFDerivAt (by simp) v u
  have hg' : ContDiffAt ℝ (((n : WithTop ℕ∞) + 1) + 1) g x_c := by
    convert hg using 2; push_cast; ring
  have hD2 := (hg'.fderiv_right le_rfl).fderiv_right (m := (n : ℕ)) le_rfl
  have hcomp := (hev.iteratedFDeriv ℝ n).eq_of_nhds
  rw [(ev v u).iteratedFDeriv_comp_left hD2 (mod_cast le_rfl),
    (ev u v).iteratedFDeriv_comp_left hD2 (mod_cast le_rfl)] at hcomp
  exact congrArg (fun M ↦ M m) hcomp

end FrechetTaylorAux

private lemma iterFDeriv_upd_snoc {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ∀ (k : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
      {x_c : E}, ContDiffAt ℝ (k + 1 : ℕ) g x_c → ∀ (i : Fin (k + 1)) (u v : E),
        iteratedFDeriv ℝ (k + 1) g x_c (Function.update (fun _ ↦ u) i v) =
          iteratedFDeriv ℝ (k + 1) g x_c (Fin.snoc (fun _ ↦ u) v)
  | 0, _, _, _, _, _, _, i, _, _ => by
    congr 1; ext r; rw [Fin.fin_one_eq_zero i]
    exact Fin.lastCases (by rw [Fin.snoc_last]; simp) (fun j ↦ Fin.elim0 j) r
  | n + 1, _, _, _, g, x_c, hg, i, u, v => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · congr 1; ext r; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.castSucc_ne_last]) r
    · have hinit : Fin.init (Function.update (fun _ : Fin (n + 2) ↦ u) j.castSucc v) =
          Function.update (fun _ : Fin (n + 1) ↦ u) j v := by ext s; simp [Fin.init, update_apply]
      have hlast : Function.update (fun _ : Fin (n + 2) ↦ u) j.castSucc v (Fin.last (n + 1)) = u :=
        Function.update_of_ne (Fin.castSucc_ne_last j).symm _ _
      have hg' : ContDiffAt ℝ (n + 1 : ℕ) (fderiv ℝ g) x_c :=
        (show ContDiffAt ℝ ((n + 1 : WithTop ℕ∞) + 1) g x_c by simpa using hg).fderiv_right le_rfl
      rw [iterFDeriv_right', hinit, hlast, iterFDeriv_upd_snoc n hg' j u v, iterFDeriv_right',
        Fin.init_snoc, Fin.snoc_last, fderiv_snd_swap hg (fun _ ↦ u) v u]
      have h1 := iterFDeriv_right' (fderiv ℝ g) x_c (Fin.snoc (fun _ : Fin n ↦ u) u)
      have h2 := iterFDeriv_right' g x_c (Fin.snoc (fun _ : Fin (n + 1) ↦ u) v)
      simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
      rw [show Fin.snoc (fun _ : Fin n ↦ u) u = fun _ : Fin (n + 1) ↦ u from
        funext fun r ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) r] at h1
      rw [← congrArg (fun L : E →L[ℝ] _ ↦ L v) h1, ← h2]

private lemma hasFDerivAt_taylorAux {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {g : E → F} {x_c : E}
    (hg : ContDiffAt ℝ (r + 1 : ℕ) g x_c) (z : E) :
    HasFDerivAt (taylorAux (r + 1) g x_c) (taylorAux r (fderiv ℝ g) x_c z) z := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (r + 1)) : HasFDerivAt
      (fun y ↦ ((k + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) g x_c (fun _ ↦ y - x_c))
      ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (fderiv ℝ g) x_c (fun _ ↦ z - x_c)) z := by
    have hgk := hg.of_le (m := (k + 1 : ℕ))
      (mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    let M := iteratedFDeriv ℝ (k + 1) g x_c
    let diag : E →L[ℝ] (Fin (k + 1) → E) := ContinuousLinearMap.pi fun _ ↦ .id ℝ E
    have hdiag : HasFDerivAt (fun y : E ↦ (fun _ : Fin (k + 1) ↦ y - x_c)) diag z := by
      simpa [diag] using diag.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x_c)
    refine (((M.hasFDerivAt (fun _ ↦ z - x_c)).comp z hdiag).const_smul
      ((k + 1).factorial : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousMultilinearMap.linearDeriv_apply, diag, ContinuousLinearMap.id_apply]
    have heach (i : Fin (k + 1)) : M (Function.update (fun _ ↦ z - x_c) i v) =
        iteratedFDeriv ℝ k (fderiv ℝ g) x_c (fun _ ↦ z - x_c) v := by
      rw [show M = iteratedFDeriv ℝ (k + 1) g x_c from rfl,
        iterFDeriv_upd_snoc k hgk i (z - x_c) v, iterFDeriv_right', Fin.init_snoc, Fin.snoc_last]
    rw [Finset.sum_congr rfl fun i _ ↦ heach i, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    congr 1; field_simp [hk1, hkfac]
  rw [show taylorAux (r + 1) g x_c = (fun _ ↦ g x_c) + fun y ↦ ∑ k ∈ Finset.range (r + 1),
      ((k + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) g x_c (fun _ ↦ y - x_c) by
    ext y; rw [taylorAux, Finset.sum_range_succ']; simp [add_comm]]
  simpa [taylorAux] using (hasFDerivAt_const (g x_c) z).add (HasFDerivAt.fun_sum hterm)

private lemma norm_sub_taylorAux_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs_open : IsOpen s) (hs_conv : Convex ℝ s) {x_c : E}
    (hx_c : x_c ∈ s) : ∀ (r : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
      {L : ℝ}, 0 ≤ L → ContDiffOn ℝ (r : ℕ) g s →
      (∀ x ∈ s, ∀ y ∈ s, ‖iteratedFDeriv ℝ r g x - iteratedFDeriv ℝ r g y‖ ≤ L * ‖x - y‖) →
      ∀ {z : E}, z ∈ s → ∀ {j : ℕ}, j ≤ r →
        ‖iteratedFDeriv ℝ j (fun y ↦ g y - taylorAux r g x_c y) z‖ ≤
          L * ‖z - x_c‖ ^ (r + 1 - j)
  | 0, _, _, _, g, _, _, _, hlip, z, hz, j, hj => by
    obtain rfl := Nat.eq_zero_of_le_zero hj; have h0 := hlip z hz x_c hx_c
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map] at h0
    simpa [taylorAux] using h0
  | r + 1, _, _, _, g, L, hL, hg, hlip, z, hz, j, hj => by
    have hg_xc := hg.contDiffAt (hs_open.mem_nhds hx_c)
    have hg' : ContDiffOn ℝ (r : ℕ) (fderiv ℝ g) s :=
      hg.fderiv_of_isOpen hs_open (by simp [Nat.cast_add])
    have hlip' (x) (hx : x ∈ s) (y) (hy : y ∈ s) :
        ‖iteratedFDeriv ℝ r (fderiv ℝ g) x - iteratedFDeriv ℝ r (fderiv ℝ g) y‖ ≤ L * ‖x - y‖ := by
      have h1 := hlip x hx y hy
      rwa [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
        Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h1
    let R_fun := fun y ↦ g y - taylorAux (r + 1) g x_c y
    let R' := fun y ↦ fderiv ℝ g y - taylorAux r (fderiv ℝ g) x_c y
    have hR_deriv (w) (hw : w ∈ s) : HasFDerivAt R_fun (R' w) w :=
      ((hg.contDiffAt (hs_open.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.sub
        (hasFDerivAt_taylorAux hg_xc w)
    cases j with
    | zero =>
      have hR_xc : R_fun x_c = 0 := by
        dsimp only [R_fun, taylorAux]; rw [Finset.sum_range_succ', Finset.sum_eq_zero
          fun k _ ↦ by rw [sub_self, (iteratedFDeriv ℝ (k + 1) g x_c).map_coord_zero 0 rfl,
            smul_zero]]; simp
      have hmvt : ‖R_fun z - R_fun x_c‖ ≤ (L * ‖z - x_c‖ ^ (r + 1)) * ‖z - x_c‖ := by
        refine (convex_segment x_c z).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (fun w hw ↦ (hR_deriv w (hs_conv.segment_subset hx_c hz hw)).differentiableAt)
          (fun w hw ↦ ?_) (left_mem_segment ℝ x_c z) (right_mem_segment ℝ x_c z)
        have hws : w ∈ s := hs_conv.segment_subset hx_c hz hw; rw [(hR_deriv w hws).fderiv]
        have hih0 := norm_sub_taylorAux_le hs_open hs_conv hx_c r hL hg' hlip' hws (Nat.zero_le r)
        simp only [norm_iteratedFDeriv_zero, Nat.sub_zero] at hih0
        have hw_le : ‖w - x_c‖ ≤ ‖z - x_c‖ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using
            (convex_closedBall x_c ‖z - x_c‖).segment_subset
              (Metric.mem_closedBall_self (norm_nonneg _))
              (by simp [Metric.mem_closedBall, dist_eq_norm]) hw
        exact hih0.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hw_le (r + 1)) hL)
      rw [norm_iteratedFDeriv_zero]
      simpa only [R_fun, hR_xc, sub_zero, Nat.sub_zero] using
        hmvt.trans_eq (by rw [mul_assoc, ← pow_succ])
    | succ m =>
      have heq_nhds : fderiv ℝ R_fun =ᶠ[𝓝 z] R' := by
        filter_upwards [hs_open.mem_nhds hz] with w hw using (hR_deriv w hw).fderiv
      have hih := norm_sub_taylorAux_le hs_open hs_conv hx_c r hL hg' hlip' hz
        (Nat.le_of_succ_le_succ hj)
      rw [← norm_iteratedFDeriv_fderiv, (heq_nhds.iteratedFDeriv ℝ m).eq_of_nhds]
      simpa [R_fun, R', show r + 1 + 1 - (m + 1) = r + 1 - m by omega] using hih

/-- **Multivariate Sobolev--Taylor remainder bound** through derivative order $r$. -/
theorem norm_iteratedFDeriv_sub_euclideanTaylorPoly_le {d r : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : TauCeti.Wkp volume Ω ⊤ (r + 1))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ (r : ℕ) f Ω)
    (hu : (TauCeti.Wkp.value (r + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hsΩ : s ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) {x_c z : EuclideanSpace ℝ (Fin d)}
    (hx_c : x_c ∈ s) (hz : z ∈ s) {j : ℕ} (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y - euclideanTaylorPoly d r f x_c y) z‖ ≤
      ‖TauCeti.Wkp.iteratedGradient r u‖ * ‖z - x_c‖ ^ (r + 1 - j) :=
  norm_sub_taylorAux_le hs_open hs_conv hx_c r (norm_nonneg _) (hf.mono hsΩ)
    (fun _ hx _ hy ↦ norm_iteratedFDeriv_sub_le_of_wkp_top u hf hu hs_conv hsΩ hx hy) hz hj

/-! ### 4. Scale-Invariant Local PHS $L^\infty$ and $\Delta^\alpha$ Error Bounds -/

private lemma phs_sub_eq_rem {d k deg : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hk : Odd k) {h : ℝ} (hh : h ≠ 0) (x_c : Euc d) {xHat : ι → Euc d}
    (hunit : IsUnit (phsSaddleMatrix d k deg xHat)) (f : Euc d → ℝ) :
    polyharmonicInterpolant d k deg (fun i ↦ x_c + h • xHat i) f - f =
      polyharmonicInterpolant d k deg (fun i ↦ x_c + h • xHat i)
        (fun z ↦ f z - euclideanTaylorPoly d deg f x_c z) -
        fun z ↦ f z - euclideanTaylorPoly d deg f x_c z := by
  let x_h : ι → Euc d := fun i ↦ x_c + h • xHat i
  let P := euclideanTaylorPoly d deg f x_c; let r_fun := fun z ↦ f z - P z
  have hunit_h := (isUnit_phsSaddleMatrix_homothety_iff hk hh x_c xHat).mpr hunit
  ext z; simp only [Pi.sub_apply]; conv_lhs => arg 1; rw [show f = r_fun + P by ext; simp [r_fun]]
  rw [polyharmonicInterpolant_add d k deg x_h r_fun P z,
    polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace hunit_h
      (euclideanTaylorPoly_mem_euclideanPolySubspace d deg f x_c) z]
  simp [r_fun]; ring

private lemma mem_ball_scale {d : ℕ} {x_c y : Euc d} {h R : ℝ} (hh : 0 < h) (hy : ‖y‖ < R) :
    ‖(x_c + h • y) - x_c‖ < h * R ∧ x_c + h • y ∈ Metric.ball x_c (h * R) := by
  have hn : ‖(x_c + h • y) - x_c‖ < h * R := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le]
    exact mul_lt_mul_of_pos_left hy hh
  exact ⟨hn, by simpa [Metric.mem_ball, dist_eq_norm] using hn⟩

private lemma abs_sub_taylor_scale_le {d deg : ℕ} {Ω : Opens (Euc d)}
    (u : TauCeti.Wkp volume Ω ⊤ (deg + 1)) {f : Euc d → ℝ} (hf : ContDiffOn ℝ (deg : ℕ) f Ω)
    (hu : (TauCeti.Wkp.value (deg + 1) u : Euc d → ℝ) =ᵐ[volume.restrict Ω] f) {x_c w : Euc d}
    {h R : ℝ} (hh : 0 < h) (hR : 0 < R) (hball : Metric.ball x_c (h * R) ⊆ (Ω : Set (Euc d)))
    (hw : ‖w‖ < R) : |f (x_c + h • w) - euclideanTaylorPoly d deg f x_c (x_c + h • w)| ≤
      ‖TauCeti.Wkp.iteratedGradient deg u‖ * (h * R) ^ (deg + 1) := by
  obtain ⟨hnw, hwb⟩ := mem_ball_scale hh hw
  have h0 := norm_iteratedFDeriv_sub_euclideanTaylorPoly_le (d := d) (r := deg) (Ω := Ω) u hf hu
    Metric.isOpen_ball (convex_ball x_c (h * R)) hball (Metric.mem_ball_self (mul_pos hh hR)) hwb
    (Nat.zero_le deg)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.sub_zero] at h0
  exact h0.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hnw.le (deg + 1)) (norm_nonneg _))

private lemma iterLap_sum_mul {d α : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) {g : ι → Euc d → ℝ} {x : Euc d} (hg : ∀ i ∈ s, ContDiffAt ℝ (2 * α : ℕ) (g i) x) :
    iteratedLaplacian α (fun z ↦ ∑ i ∈ s, g i z * c i) x =
      ∑ i ∈ s, iteratedLaplacian α (g i) x * c i := by
  classical
  suffices ∀ t : Finset ι, (∀ i ∈ t, ContDiffAt ℝ (2 * α : ℕ) (g i) x) →
      iteratedLaplacian α (fun z ↦ ∑ i ∈ t, g i z * c i) =ᶠ[𝓝 x]
        fun z ↦ ∑ i ∈ t, iteratedLaplacian α (g i) z * c i from (this s hg).eq_of_nhds
  intro t; induction t using Finset.induction_on with
  | empty => intro _; exact EventuallyEq.of_eq (iteratedLaplacian_zero_fun α)
  | insert a t ha ih =>
    intro ht; have ha_cd := ht a (Finset.mem_insert_self a t)
    have ht_cd : ContDiffAt ℝ (2 * α : ℕ) (fun z ↦ ∑ i ∈ t, g i z * c i) x :=
      ContDiffAt.sum fun i hi ↦ (ht i (Finset.mem_insert_of_mem hi)).mul contDiffAt_const
    rw [show (fun z ↦ ∑ i ∈ insert a t, g i z * c i) =
        c a • g a + fun z ↦ ∑ i ∈ t, g i z * c i by ext z; simp [Finset.sum_insert ha, mul_comm]]
    refine (iteratedLaplacian_add_nhds (contDiffAt_const.smul ha_cd) ht_cd).trans ?_
    filter_upwards [iteratedLaplacian_smul_nhds (c a) ha_cd,
      ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)] with z hz₁ hz₂
    change iteratedLaplacian α (c a • g a) z +
      iteratedLaplacian α (fun w ↦ ∑ i ∈ t, g i w * c i) z = _
    rw [hz₁, hz₂, Finset.sum_insert ha, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Full-augmentation local PHS $\Delta^\alpha$ error bound** ($2\alpha \le \mathrm{deg}$). -/
theorem abs_iteratedLaplacian_polyharmonicInterpolant_sub_le_of_le {d k deg α : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hk : Odd k) (hαk : 2 * α < k) (hαdeg : 2 * α ≤ deg)
    {xHat : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k deg xHat))
    {KHat : Set (EuclideanSpace ℝ (Fin d))} (hK_compact : IsCompact KHat) {R : ℝ} (hR : 0 < R)
    (hKR : ∀ y ∈ KHat, ‖y‖ < R) (hxR : ∀ i, ‖xHat i‖ < R) :
    ∃ C_high : ℝ, 0 ≤ C_high ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))}
      (x_c : EuclideanSpace ℝ (Fin d)) {h : ℝ}, 0 < h →
      Metric.ball x_c (h * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ (u : TauCeti.Wkp volume Ω ⊤ (deg + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiffOn ℝ (deg : ℕ) f Ω →
        (TauCeti.Wkp.value (deg + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f →
        ∀ x ∈ (fun y ↦ x_c + h • y) '' KHat,
          |iteratedLaplacian α (polyharmonicInterpolant d k deg
              (fun i ↦ x_c + h • xHat i) f - f) x| ≤
            C_high * h ^ (deg + 1 - 2 * α) * ‖TauCeti.Wkp.iteratedGradient deg u‖ := by
  have h2α_k : 2 * α ≤ k - 1 := by omega
  let ψHat := phsCardinalBasis d k deg xHat
  have hcard_cd (i : ι) : ContDiff ℝ (2 * α : ℕ) (ψHat i) :=
    (contDiff_phsCardinalBasis_of_odd hk xHat i).of_le (m := (2 * α : ℕ)) (by exact_mod_cast h2α_k)
  let leb_α : Euc d → ℝ := fun y ↦ ∑ i : ι, |iteratedLaplacian α (ψHat i) y|
  have hleb_cont : Continuous leb_α := continuous_finsetSum _ fun i _ ↦
    continuous_abs.comp ((hcard_cd i).iteratedLaplacian (k := 0) (by simp)).continuous
  obtain ⟨B, hB⟩ := hK_compact.exists_bound_of_continuousOn hleb_cont.continuousOn
  let M_α : ℝ := max 0 B; have hM_nonneg : 0 ≤ M_α := le_max_left 0 B
  let C_high : ℝ := M_α * R ^ (deg + 1) + (d : ℝ) ^ α * R ^ (deg + 1 - 2 * α)
  refine ⟨C_high, by positivity, fun {Ω} x_c {h} hh hball u {f} hf hu x hx ↦ ?_⟩
  rcases hx with ⟨y, hy, rfl⟩
  let x_h : ι → Euc d := fun i ↦ x_c + h • xHat i
  let r_fun := fun z ↦ f z - euclideanTaylorPoly d deg f x_c z
  let G_u := ‖TauCeti.Wkp.iteratedGradient deg u‖
  obtain ⟨hxy_norm, hxy_ball⟩ := mem_ball_scale hh (hKR y hy)
  have hInt_cd := ((contDiff_polyharmonicInterpolant_of_odd (deg := deg) hk x_h r_fun).of_le
    (m := (2 * α : ℕ)) (by exact_mod_cast h2α_k)).contDiffAt (x := x_c + h • y)
  have hr_cd : ContDiffAt ℝ (2 * α : ℕ) r_fun (x_c + h • y) :=
    ((hf.contDiffAt (Ω.isOpen.mem_nhds (hball hxy_ball))).of_le
      (m := (2 * α : ℕ)) (by exact_mod_cast hαdeg)).sub (contDiff_of_mem_euclideanPolySubspace
        (euclideanTaylorPoly_mem_euclideanPolySubspace d deg f x_c) (2 * α : ℕ)).contDiffAt
  rw [phs_sub_eq_rem hk hh.ne' x_c hunit f, (iteratedLaplacian_sub_nhds hInt_cd hr_cd).eq_of_nhds]
  have hcard_scale (i : ι) : iteratedLaplacian α (phsCardinalBasis d k deg x_h i) (x_c + h • y) =
      (h⁻¹) ^ (2 * α) * iteratedLaplacian α (ψHat i) y := by
    have h1 := iterLap_homothety (α := α) h x_c (phsCardinalBasis d k deg x_h i) y
    rw [show (fun z ↦ phsCardinalBasis d k deg x_h i (x_c + h • z)) = ψHat i from
      funext (phsCardinalBasis_homothety hk hh.ne' x_c hunit i)] at h1
    have hh2α : h ^ (2 * α) ≠ 0 := pow_ne_zero (2 * α) hh.ne'
    rw [inv_pow]; field_simp [hh2α]; linarith
  have hterm₁_eq : iteratedLaplacian α (polyharmonicInterpolant d k deg x_h r_fun) (x_c + h • y) =
      ∑ i : ι, ((h⁻¹) ^ (2 * α) * iteratedLaplacian α (ψHat i) y) * r_fun (x_h i) := by
    rw [show polyharmonicInterpolant d k deg x_h r_fun =
        fun z ↦ ∑ i : ι, phsCardinalBasis d k deg x_h i z * r_fun (x_h i) from
      funext fun z ↦ (polyharmonicInterpolant_eq_sum_cardinalBasis d k deg x_h r_fun z).trans
        (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _),
      iterLap_sum_mul Finset.univ (fun i ↦ r_fun (x_h i)) fun i _ ↦
        ((contDiff_phsCardinalBasis_of_odd hk x_h i).of_le
          (m := (2 * α : ℕ)) (by exact_mod_cast h2α_k)).contDiffAt]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcard_scale i]
  have hpow_cancel : (h⁻¹) ^ (2 * α) * (h * R) ^ (deg + 1) =
      R ^ (deg + 1) * h ^ (deg + 1 - 2 * α) := by
    rw [mul_pow, show deg + 1 = 2 * α + (deg + 1 - 2 * α) by omega, pow_add, inv_pow]
    have hh2α : h ^ (2 * α) ≠ 0 := pow_ne_zero (2 * α) hh.ne'
    field_simp [hh2α]; rw [show 2 * α + (deg + 1 - 2 * α) = deg + 1 by omega]
  have hy_leb : leb_α y ≤ M_α := (le_abs_self _).trans ((hB y hy).trans (le_max_right 0 B))
  have hterm₁ : |iteratedLaplacian α (polyharmonicInterpolant d k deg x_h r_fun) (x_c + h • y)| ≤
      M_α * R ^ (deg + 1) * h ^ (deg + 1 - 2 * α) * G_u := by
    rw [hterm₁_eq]
    have heach (i : ι) : |((h⁻¹) ^ (2 * α) * iteratedLaplacian α (ψHat i) y) * r_fun (x_h i)| ≤
        (h⁻¹) ^ (2 * α) * |iteratedLaplacian α (ψHat i) y| * (G_u * (h * R) ^ (deg + 1)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (h⁻¹) ^ (2 * α))]
      exact mul_le_mul_of_nonneg_left
        (abs_sub_taylor_scale_le u hf hu hh hR hball (hxR i)) (by positivity)
    have hsum : |∑ i : ι, ((h⁻¹) ^ (2 * α) * iteratedLaplacian α (ψHat i) y) * r_fun (x_h i)| ≤
        leb_α y * ((h⁻¹) ^ (2 * α) * (h * R) ^ (deg + 1)) * G_u :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ heach i)).trans_eq <| by
        dsimp [leb_α]; rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine hsum.trans ?_; rw [hpow_cancel, ← mul_assoc (leb_α y)]; dsimp only [G_u]; gcongr
  have hterm₂ : |iteratedLaplacian α r_fun (x_c + h • y)| ≤
      (d : ℝ) ^ α * R ^ (deg + 1 - 2 * α) * h ^ (deg + 1 - 2 * α) * G_u := by
    have hrem := norm_iteratedFDeriv_sub_euclideanTaylorPoly_le (d := d) (r := deg) (Ω := Ω) u hf
      hu Metric.isOpen_ball (convex_ball x_c (h * R)) hball (Metric.mem_ball_self (mul_pos hh hR))
      hxy_ball hαdeg
    refine (abs_iteratedLaplacian_le_norm_iteratedFDeriv hr_cd).trans ?_
    refine (mul_le_mul_of_nonneg_left (hrem.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hxy_norm.le _) (norm_nonneg _)))
        (by positivity)).trans_eq (by dsimp only [G_u]; rw [mul_pow]; ring)
  exact (abs_sub _ _).trans (by dsimp [C_high, G_u] at hterm₁ hterm₂ ⊢; linarith)

/-- **Scale-invariant local PHS $L^\infty$ error bound** of order $O(h^{\mathrm{deg}+1})$. -/
theorem abs_polyharmonicInterpolant_sub_le {d k deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : Odd k) {xHat : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d k deg xHat)) {KHat : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact KHat) {R : ℝ} (hR : 0 < R) (hKR : ∀ y ∈ KHat, ‖y‖ < R)
    (hxR : ∀ i, ‖xHat i‖ < R) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))}
      (x_c : EuclideanSpace ℝ (Fin d)) {h : ℝ}, 0 < h →
      Metric.ball x_c (h * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ (u : TauCeti.Wkp volume Ω ⊤ (deg + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiffOn ℝ (deg : ℕ) f Ω →
        (TauCeti.Wkp.value (deg + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f →
        ∀ x ∈ (fun y ↦ x_c + h • y) '' KHat,
          |polyharmonicInterpolant d k deg (fun i ↦ x_c + h • xHat i) f x - f x| ≤
            C₀ * h ^ (deg + 1) * ‖TauCeti.Wkp.iteratedGradient deg u‖ := by
  obtain ⟨C, hC0, hC⟩ := abs_iteratedLaplacian_polyharmonicInterpolant_sub_le_of_le (α := 0) hk
    (by simpa using Odd.pos hk) (Nat.zero_le deg) hunit hK_compact hR hKR hxR
  exact ⟨C, hC0, fun {Ω} x_c {h} hh hball u {f} hf hu x hx ↦ by
    simpa using hC x_c hh hball u hf hu x hx⟩

/-- **Canonical auxiliary-interpolant splitting for $\Delta^\alpha$** when $2\alpha < k$. -/
theorem iteratedLaplacian_polyharmonicInterpolant_splitting {d k deg degAux α : ℕ} {ι ι' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (hk : Odd k) (hαk : 2 * α < k)
    (xNodes : ι → EuclideanSpace ℝ (Fin d)) (xNodesAux : ι' → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (2 * α : ℕ) f x) :
    iteratedLaplacian α (polyharmonicInterpolant d k deg xNodes f - f) x =
      iteratedLaplacian α
        (polyharmonicInterpolant d k deg xNodes f - polyharmonicInterpolant d k degAux xNodesAux f)
          x + iteratedLaplacian α (polyharmonicInterpolant d k degAux xNodesAux f - f) x := by
  have h2α : 2 * α ≤ k - 1 := by omega
  have hIm := ((contDiff_polyharmonicInterpolant_of_odd (deg := deg) hk xNodes f).of_le
    (m := (2 * α : ℕ)) (by exact_mod_cast h2α)).contDiffAt (x := x)
  have hIaux := ((contDiff_polyharmonicInterpolant_of_odd (deg := degAux) hk xNodesAux f).of_le
    (m := (2 * α : ℕ)) (by exact_mod_cast h2α)).contDiffAt (x := x)
  rw [show polyharmonicInterpolant d k deg xNodes f - f =
      (polyharmonicInterpolant d k deg xNodes f - polyharmonicInterpolant d k degAux xNodesAux f) +
      (polyharmonicInterpolant d k degAux xNodesAux f - f) by ext; simp]
  exact (iteratedLaplacian_add_nhds (hIm.sub hIaux) (hIaux.sub hf)).eq_of_nhds

/-- **Reduced-augmentation two-seminorm PHS $\Delta^\alpha$ error bound**
($\mathrm{deg} < 2\alpha$). -/
theorem abs_iteratedLaplacian_polyharmonicInterpolant_sub_le_of_lt {d k deg α : ℕ} {ι ι' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (hk : Odd k) (hαk : 2 * α < k)
    (hdeg : deg < 2 * α) {KHat : Set (EuclideanSpace ℝ (Fin d))} (hK_compact : IsCompact KHat)
    (hK_nonempty : KHat.Nonempty) (hK_reg : KHat ⊆ closure (interior KHat))
    {xHat : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k deg xHat))
    {xHatAux : ι' → EuclideanSpace ℝ (Fin d)}
    (hunitAux : IsUnit (phsSaddleMatrix d k (2 * α) xHatAux)) {R : ℝ} (hR : 0 < R)
    (hKR : ∀ y ∈ KHat, ‖y‖ < R) (hxR : ∀ i, ‖xHat i‖ < R) (hxAuxR : ∀ j, ‖xHatAux j‖ < R) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))}
      (x_c : EuclideanSpace ℝ (Fin d)) {h : ℝ}, 0 < h →
      Metric.ball x_c (h * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ (u : TauCeti.Wkp volume Ω ⊤ (2 * α + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiffOn ℝ (2 * α : ℕ) f Ω →
        (TauCeti.Wkp.value (2 * α + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f →
        ∀ x ∈ (fun y ↦ x_c + h • y) '' KHat,
          |iteratedLaplacian α (polyharmonicInterpolant d k deg
              (fun i ↦ x_c + h • xHat i) f - f) x| ≤
            C₁ * h ^ ((deg : ℤ) + 1 - (2 * α : ℤ)) *
              ‖TauCeti.Wkp.iteratedGradient deg
                (wkpDropOrder (by omega : deg + 1 ≤ 2 * α + 1) u)‖ +
            C₂ * h * ‖TauCeti.Wkp.iteratedGradient (2 * α) u‖ := by
  let VHat := Submodule.span ℝ ((Set.range fun i : ι ↦ phsCardinalBasis d k deg xHat i) ∪
    (Set.range fun j : ι' ↦ phsCardinalBasis d k (2 * α) xHatAux j))
  have : FiniteDimensional ℝ VHat :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have h2α_k : 2 * α ≤ k - 1 := by omega
  have hV_smooth (v) (hv : v ∈ VHat) : ContDiff ℝ (2 * α : ℕ) v := by
    induction hv using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact (contDiff_phsCardinalBasis_of_odd hk xHat i).of_le
          (m := (2 * α : ℕ)) (mod_cast h2α_k)
      · exact (contDiff_phsCardinalBasis_of_odd hk xHatAux j).of_le
          (m := (2 * α : ℕ)) (mod_cast h2α_k)
    | zero => exact contDiff_const
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul _ _ _ h₁ => exact contDiff_const.smul h₁
  obtain ⟨C_inv, hCi0, hC_inv⟩ :=
    exists_homothetic_iteratedLaplacian_inverse_ineq hK_compact hK_nonempty hK_reg hV_smooth
  obtain ⟨C₀_m, hCm0, hC₀_m⟩ := abs_polyharmonicInterpolant_sub_le hk hunit hK_compact hR hKR hxR
  obtain ⟨C₀_aux, hCa0, hC₀_aux⟩ :=
    abs_polyharmonicInterpolant_sub_le hk hunitAux hK_compact hR hKR hxAuxR
  obtain ⟨C_high_aux, hCha0, hC_high_aux⟩ :=
    abs_iteratedLaplacian_polyharmonicInterpolant_sub_le_of_le hk hαk le_rfl hunitAux hK_compact hR
      hKR hxAuxR
  refine ⟨C_inv * C₀_m, C_inv * C₀_aux + C_high_aux, by positivity, by positivity,
    fun {Ω} x_c {h} hh hball u {f} hf hu x hx ↦ ?_⟩
  let x_h : ι → Euc d := fun i ↦ x_c + h • xHat i
  let xAux_h : ι' → Euc d := fun j ↦ x_c + h • xHatAux j
  let u_m := wkpDropOrder (by omega : deg + 1 ≤ 2 * α + 1) u
  let s_m := polyharmonicInterpolant d k deg x_h f
  let s_aux := polyharmonicInterpolant d k (2 * α) xAux_h f
  let G_m := ‖TauCeti.Wkp.iteratedGradient deg u_m‖
  let G_aux := ‖TauCeti.Wkp.iteratedGradient (2 * α) u‖
  have hf_m : ContDiffOn ℝ (deg : ℕ) f Ω := hf.of_le (m := (deg : ℕ)) (by exact_mod_cast hdeg.le)
  have hu_m : (TauCeti.Wkp.value (deg + 1) u_m : Euc d → ℝ) =ᵐ[volume.restrict Ω] f := by
    rwa [value_wkpDropOrder]
  have hv_mem : (fun y ↦ (s_m - s_aux) (x_c + h • y)) ∈ VHat := by
    rw [show (fun y ↦ (s_m - s_aux) (x_c + h • y)) =
        (∑ i : ι, f (x_h i) • phsCardinalBasis d k deg xHat i) -
          ∑ j : ι', f (xAux_h j) • phsCardinalBasis d k (2 * α) xHatAux j by
      ext y; simp only [s_m, s_aux, Pi.sub_apply, polyharmonicInterpolant_eq_sum_cardinalBasis,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact congrArg₂ _
        (Finset.sum_congr rfl fun i _ ↦ by
          rw [phsCardinalBasis_homothety hk hh.ne' x_c hunit i y])
        (Finset.sum_congr rfl fun j _ ↦ by
          rw [phsCardinalBasis_homothety hk hh.ne' x_c hunitAux j y])]
    exact VHat.sub_mem
      (VHat.sum_mem fun i _ ↦ VHat.smul_mem _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
      (VHat.sum_mem fun j _ ↦ VHat.smul_mem _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩)))
  let M_diff : ℝ := C₀_m * h ^ (deg + 1) * G_m + C₀_aux * h ^ (2 * α + 1) * G_aux
  have hdiff_bd (z) (hz : z ∈ (fun y ↦ x_c + h • y) '' KHat) : |(s_m - s_aux) z| ≤ M_diff := by
    rw [show (s_m - s_aux) z = (s_m z - f z) - (s_aux z - f z) by simp]
    exact (abs_sub _ _).trans (add_le_add (hC₀_m x_c hh hball u_m hf_m hu_m z hz)
      (hC₀_aux x_c hh hball u hf hu z hz))
  have hinv_est := hC_inv x_c hh.ne' hv_mem (by positivity) hdiff_bd x hx
  have haux_est := hC_high_aux x_c hh hball u hf hu x hx
  have hxΩ : x ∈ Ω := by rcases hx with ⟨y, hy, rfl⟩; exact hball (mem_ball_scale hh (hKR y hy)).2
  rw [iteratedLaplacian_polyharmonicInterpolant_splitting (degAux := 2 * α) hk hαk x_h xAux_h
    (hf.contDiffAt (Ω.isOpen.mem_nhds hxΩ))]
  have hp₁ : |h| ^ (-(2 * α : ℤ)) * h ^ (deg + 1) = h ^ ((deg : ℤ) + 1 - (2 * α : ℤ)) := by
    rw [abs_of_pos hh, ← zpow_natCast h (deg + 1), ← zpow_add₀ hh.ne']; congr 1; push_cast; ring
  have hp₂ : |h| ^ (-(2 * α : ℤ)) * h ^ (2 * α + 1) = h := by
    rw [abs_of_pos hh, ← zpow_natCast h (2 * α + 1), ← zpow_add₀ hh.ne',
      show -(2 * α : ℤ) + ((2 * α + 1 : ℕ) : ℤ) = 1 by push_cast; ring, zpow_one]
  rw [show h ^ (2 * α + 1 - 2 * α) = h by rw [show 2 * α + 1 - 2 * α = 1 by omega, pow_one]]
    at haux_est
  refine (abs_add_le _ _).trans ((add_le_add hinv_est haux_est).trans_eq ?_)
  dsimp [M_diff, G_m, G_aux]
  linear_combination C_inv * C₀_m * G_m * hp₁ + C_inv * C₀_aux * G_aux * hp₂

/-! ### 5. Concrete Cubic PHS Reduced-Augmentation Non-Vacuity Witness -/

private lemma quad_decomp_one {p : Euc 1 → ℝ} (hp : p ∈ euclideanPolySubspace 1 2) :
    ∃ a b c : ℝ, ∀ z : Euc 1, p z = a + b * z 0 + c * (z 0) ^ 2 := by
  induction hp using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨β, rfl⟩ := hu; have hβ : β.1 0 ≤ 2 := by simpa using β.2
    rcases (show β.1 0 = 0 ∨ β.1 0 = 1 ∨ β.1 0 = 2 by omega) with h0 | h1 | h2
    · exact ⟨1, 0, 0, fun z ↦ by simp [euclideanMonomial_def, h0]⟩
    · exact ⟨0, 1, 0, fun z ↦ by simp [euclideanMonomial_def, h1]⟩
    · exact ⟨0, 0, 1, fun z ↦ by simp [euclideanMonomial_def, h2]⟩
  | zero => exact ⟨0, 0, 0, fun _ ↦ by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    rcases h₁ with ⟨a₁, b₁, c₁, h₁⟩; rcases h₂ with ⟨a₂, b₂, c₂, h₂⟩
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, fun z ↦ by simp only [Pi.add_apply, h₁ z, h₂ z]; ring⟩
  | smul r _ _ h₁ =>
    rcases h₁ with ⟨a₁, b₁, c₁, h₁⟩
    exact ⟨r * a₁, r * b₁, r * c₁, fun z ↦ by simp only [Pi.smul_apply, smul_eq_mul, h₁ z]; ring⟩

/-- **Concrete cubic PHS reduced-augmentation witness** ($d = 1, k = 3, \alpha = 1, \mathrm{deg} =
0$) on $\Omega = B(0, 4)$ for $f(z) = z_0^3 \in W^{3, \infty}(\Omega) \cap C^2(\Omega)$. -/
theorem cubicPhs_reducedAugmentation_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 4, Metric.isOpen_ball⟩
    let KHat : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let xHat : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ if i = 0 then (-1 / 2 : ℝ) • e₀ else (1 / 2 : ℝ) • e₀
    let xHatAux : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ if j = 0 then -e₀ else if j = 1 then 0 else e₀
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (z 0) ^ 3
    IsUnit (phsSaddleMatrix 1 3 0 xHat) ∧ IsUnit (phsSaddleMatrix 1 3 2 xHatAux) ∧
      ∃ (u : TauCeti.Wkp volume Ω ⊤ 3) (C₁ C₂ : ℝ),
        0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (TauCeti.Wkp.value 3 u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Ω] f ∧
        ∀ x ∈ KHat,
          |iteratedLaplacian 1 (polyharmonicInterpolant 1 3 0 xHat f - f) x| ≤
            C₁ * ‖TauCeti.Wkp.iteratedGradient 0 (wkpDropOrder (by decide : 1 ≤ 3) u)‖ +
            C₂ * ‖TauCeti.Wkp.iteratedGradient 2 u‖ := by
  intro e₀ Ω KHat xHat xHatAux f
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_diff : ‖xHat 0 - xHat 1‖ = 1 := by
    rw [show xHat 0 - xHat 1 = (-1 : ℝ) • e₀ by ext i; fin_cases i; simp [xHat, e₀]; ring,
      norm_smul, he₀_norm]; norm_num
  have hunit₁ : IsUnit (phsSaddleMatrix 1 3 0 xHat) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (phsSaddleMatrix 1 3 0 xHat))).mp ?_
    rw [Submodule.eq_bot_iff]; intro v hv
    have hv0 : phsSaddleMatrix 1 3 0 xHat *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    let cv : Fin 2 → ℝ := fun i ↦ v (Sum.inl i)
    let av : MvPolynomial.PrincipalLattice 1 0 → ℝ := fun α ↦ v (Sum.inr α)
    have hv_el : v = Sum.elim cv av := by ext s; cases s <;> rfl
    rw [hv_el, show (0 : Fin 2 ⊕ MvPolynomial.PrincipalLattice 1 0 → ℝ) =
      Sum.elim (0 : Fin 2 → ℝ) (0 : MvPolynomial.PrincipalLattice 1 0 → ℝ) by
        ext s; cases s <;> rfl, phsSaddleMatrix_mulVec_iff] at hv0
    let α₀ : MvPolynomial.PrincipalLattice 1 0 := ⟨0, by simp⟩
    have hα (α : MvPolynomial.PrincipalLattice 1 0) : α = α₀ := by
      ext j; fin_cases j; simpa [α₀] using α.2
    have hsc : cv 0 + cv 1 = 0 := by simpa [Fin.sum_univ_two, α₀] using hv0.2 α₀
    have hk_self (i) : polyharmonicKernel 3 (xHat i) (xHat i) = 0 := by simp
    have hk01 : polyharmonicKernel 3 (xHat 0) (xHat 1) = 1 := by
      rw [polyharmonicKernel_def, polyharmonicProfile_of_odd (by decide : Odd 3), hnorm_diff]
      norm_num
    have hk10 : polyharmonicKernel 3 (xHat 1) (xHat 0) = 1 := by
      rw [polyharmonicKernel_def, norm_sub_rev, ← polyharmonicKernel_def, hk01]
    have hpsum (z) : (∑ α : MvPolynomial.PrincipalLattice 1 0,
        av α * euclideanMonomial 1 α.1 z) = av α₀ := by
      rw [show (Finset.univ : Finset (MvPolynomial.PrincipalLattice 1 0)) = {α₀} by
        ext α; simp [hα α]]; simp [α₀]
    have hr0 := hv0.1 0; have hr1 := hv0.1 1
    simp only [Fin.sum_univ_two, hk_self, hk01, hk10, hpsum, Pi.zero_apply] at hr0 hr1
    have h0s : cv 0 = 0 ∧ cv 1 = 0 ∧ av α₀ = 0 := ⟨by linarith, by linarith, by linarith⟩
    rw [hv_el]; ext s; cases s with
    | inl i => fin_cases i <;> simp [h0s]
    | inr α => simp [hα α, h0s]
  have hinj_aux : Function.Injective xHatAux := fun i j hij ↦ by
    have h0 : xHatAux i 0 = xHatAux j 0 := congrArg (· 0) hij
    fin_cases i <;> fin_cases j <;> simp [xHatAux, e₀] at h0 ⊢ <;> norm_num at h0
  have huni_aux : IsPolyUnisolventOn 1 2 xHatAux := fun p hp hvan ↦ by
    obtain ⟨a, b, c, hp_eq⟩ := quad_decomp_one hp
    have h0 : a + b * (-1) + c = 0 := by simpa [hp_eq, xHatAux, e₀] using hvan 0
    have ha : a = 0 := by simpa [hp_eq, xHatAux, e₀] using hvan 1
    have h2 : a + b + c = 0 := by simpa [hp_eq, xHatAux, e₀] using hvan 2
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := ⟨ha, by linarith, by linarith⟩
    ext z; simp [hp_eq z]
  have hunit₂ : IsUnit (phsSaddleMatrix 1 3 2 xHatAux) :=
    (isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (by decide) (by decide) hinj_aux).mpr huni_aux
  have hK_reg : KHat ⊆ closure (interior KHat) := by
    have : Nontrivial (Euc 1) := ⟨0, e₀, fun h ↦ by simpa [e₀] using congrArg (· 0) h⟩
    exact ((closure_ball (0 : Euc 1) (by norm_num : (1 / 2 : ℝ) ≠ 0)).symm).subset.trans
      (closure_mono Metric.ball_subset_interior_closedBall)
  have hKR (y) (hy : y ∈ KHat) : ‖y‖ < (2 : ℝ) := by
    linarith [show ‖y‖ ≤ 1 / 2 by simpa [KHat, Metric.mem_closedBall] using hy]
  have hxR (i : Fin 2) : ‖xHat i‖ < (2 : ℝ) := by
    fin_cases i <;> simp [xHat, norm_smul, he₀_norm] <;> norm_num
  have hxAuxR (j : Fin 3) : ‖xHatAux j‖ < (2 : ℝ) := by
    fin_cases j <;> simp [xHatAux, he₀_norm]
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    abs_iteratedLaplacian_polyharmonicInterpolant_sub_le_of_lt (k := 3) (deg := 0) (α := 1) ⟨1, rfl⟩
      (by decide) (by decide) (isCompact_closedBall 0 (1 / 2))
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hK_reg hunit₁ hunit₂ (by norm_num) hKR hxR
      hxAuxR
  have hf_cd : ContDiff ℝ ⊤ f := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).pow 3
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := ⊤) 3 isOpen_univ (hf_cd.of_le (by simp)).contDiffOn
    (isCompact_closedBall (0 : Euc 1) 4) Metric.ball_subset_closedBall (subset_univ _)
  refine ⟨hunit₁, hunit₂, u, C₁, C₂, hC₁, hC₂, hu, fun x hx ↦ ?_⟩
  simpa using hbound (Ω := Ω) 0 (h := 1) zero_lt_one (Metric.ball_subset_ball (by norm_num)) u
    (hf_cd.of_le (by simp)).contDiffOn hu x ⟨x, hx, by simp⟩

end RadialBasis
