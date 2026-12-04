module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalQuantization

/-!
# Exact Finite-Step Left Parametrix and Local Semiclassical Elliptic Estimate

We represent semiclassical differential operators on $\mathbb{R}^d$ with $C_b^\infty$ coefficients
via finite lists of `SemiclassicalDiffTerm d`, prove the exact finite integration-by-parts
expansion `fourierOpR_scaleX_diffOpApply`, construct the exact $M$-step left parametrix symbols
`parametrixSym` (with zero frequency cutoffs and zero asymptotic sums), and deduce the uniform
local semiclassical elliptic regularity estimate `local_semiclassical_parametrix_estimate`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.SemiclassicalDiffTerm`: a single semiclassical differential
  term $h^{\mathrm{hPow}} c(x) \partial^{\mathrm{derivs}}$ with $C_b^\infty$ coefficient and
  $|\mathrm{derivs}| \le \mathrm{hPow}$.
- `Microlocal.SemiclassicalAnalysis.diffOpApply`,
  `Microlocal.SemiclassicalAnalysis.diffOpPrincipalSym`,
  `Microlocal.SemiclassicalAnalysis.diffOpIbpSym`: Schwartz-space action, semiclassical principal
  symbol, and integration-by-parts expansion symbols of a list of semiclassical differential terms,
  with order and support properties (`isUnifSymbol_diffOpPrincipalSym`, `isUnifSymbol_diffOpIbpSym`,
  `diffOpIbpSym_zero`, `diffOpIbpSym_vanish_on_open`).
- `Microlocal.SemiclassicalAnalysis.fourierOpR_scaleX_diffOpApply`: exact finite-order
  integration-by-parts expansion of `fourierOpR (scaleX h q)` composed with the dilated operator
  `diffOpApply terms h`.
- `Microlocal.SemiclassicalAnalysis.parametrixSym`: exact recursive $M$-step left parametrix
  symbols.
- `Microlocal.SemiclassicalAnalysis.local_semiclassical_parametrix_estimate_cutoff`: uniform-in-
  $h \in (0, 1]$ local semiclassical elliptic regularity estimate with $\hat{\chi}$ cutoff on
  $P_h u$:
  $\|\tilde{\chi} u\|_{H_h^s} \le C \|\hat{\chi} P_h u\|_{H_h^{s - k}} + C h^K \|u\|_{H_h^{-N}}$.
- `Microlocal.SemiclassicalAnalysis.local_semiclassical_parametrix_estimate_localized`: full
  3-cutoff localized semiclassical elliptic regularity estimate
  $\|\tilde{\chi} u\|_{H_h^s} \le C \|\hat{\chi} P_h (\chi_{\mathrm{out}} u)\|_{H_h^{s - k}}
  + C h^K \|\chi_{\mathrm{out}} u\|_{H_h^{-N}}$.
- `Microlocal.SemiclassicalAnalysis.local_semiclassical_parametrix_estimate`: unlocalized
  corollary $\|\tilde{\chi} u\|_{H_h^s} \le C \|P_h u\|_{H_h^{s - k}} + C h^K \|u\|_{H_h^{-N}}$.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset ContinuousLinearMap Set Filter
open scoped SchwartzMap RealInnerProductSpace ENNReal NNReal ContDiff Topology

namespace Microlocal

namespace SemiclassicalAnalysis

section FiniteParametrix

variable {d : ℕ}

/-- A single term `h^{hPow} * coeff(x) * ∂^{derivs}` of a semiclassical differential operator
on $\mathbb{R}^d$ with $C_b^\infty$ coefficients and `derivs.length ≤ hPow`. -/
structure SemiclassicalDiffTerm (d : ℕ) where
  /-- Power of the semiclassical parameter `h` multiplying `∂^{derivs}`. -/
  hPow : ℕ
  /-- Multi-index list of coordinate derivatives. -/
  derivs : List (Fin d)
  /-- Smooth bounded-derivative complex coefficient function. -/
  coeff : TauCeti.CoordinateSpace d → ℂ
  /-- $C_b^\infty$ regularity of `coeff`. -/
  coeff_cb : IsCbSmooth coeff
  /-- Semiclassical order condition `|derivs| ≤ hPow`. -/
  len_le : derivs.length ≤ hPow

/-- Action of a list of semiclassical differential terms on Schwartz space. -/
@[expose] def diffOpApply (terms : List (SemiclassicalDiffTerm d)) (h : ℝ)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
  (terms.map fun t ↦
    (h : ℂ) ^ t.hPow • (SchwartzMap.smulLeftCLM ℂ t.coeff (listCoordDerivOp t.derivs u))).sum

/-- The empty list of semiclassical differential terms acts as zero on Schwartz space. -/
@[simp] lemma diffOpApply_nil (h : ℝ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    diffOpApply ([] : List (SemiclassicalDiffTerm d)) h u = 0 := rfl

/-- Action of a nonempty list `t :: ts` of semiclassical differential terms on Schwartz space. -/
@[simp] lemma diffOpApply_cons (t : SemiclassicalDiffTerm d)
    (ts : List (SemiclassicalDiffTerm d)) (h : ℝ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    diffOpApply (t :: ts) h u =
      (h : ℂ) ^ t.hPow • (SchwartzMap.smulLeftCLM ℂ t.coeff (listCoordDerivOp t.derivs u)) +
        diffOpApply ts h u := rfl

/-- Semiclassical principal symbol of a list of semiclassical differential terms:
the sum of `coeff(x) * ∏ (i * ξ_j)` over all terms with `hPow = derivs.length`. -/
@[expose] def diffOpPrincipalSym (terms : List (SemiclassicalDiffTerm d)) :
    TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ :=
  fun p ↦ (terms.map fun t ↦
    if t.hPow = t.derivs.length then
      t.coeff p.1 * (t.derivs.map fun j ↦ Complex.I * (p.2 j : ℂ)).prod
    else 0).sum

/-- `r`-th power-of-`h` IBP symbol produced when applying `fourierOpR (scaleX h q)` to the
dilated operator `diffOpApply terms h`. -/
@[expose] def diffOpIbpSym (terms : List (SemiclassicalDiffTerm d)) (r : ℕ)
    (q : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) :
    TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ :=
  fun p ↦ (terms.map fun t ↦
    if t.hPow - t.derivs.length ≤ r then
      ibpTerm t.derivs (r - (t.hPow - t.derivs.length)) (fun z ↦ q z * t.coeff z.1) p
    else 0).sum

private lemma isUnifSymbol_finset_sum {ι : Type*} {s : Finset ι} {m : ℝ}
    {f : ι → TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hf : ∀ i ∈ s, IsUnifSymbol m (f i)) :
    IsUnifSymbol m (fun p ↦ ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isUnifSymbol_zero (d := d) m
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun p ↦ ∑ i ∈ insert a s, f i p) = f a + (fun p ↦ ∑ i ∈ s, f i p) := by
      funext p; rw [Finset.sum_insert ha]; rfl
    rw [heq]; exact h1.add h2

/-- If every term in `terms` has semiclassical power `t.hPow ≤ k`, then the principal symbol
`diffOpPrincipalSym terms` belongs to `IsUnifSymbol (k : ℝ)`. -/
lemma isUnifSymbol_diffOpPrincipalSym {k : ℕ} (terms : List (SemiclassicalDiffTerm d))
    (hk : ∀ t ∈ terms, t.hPow ≤ k) :
    IsUnifSymbol (k : ℝ) (diffOpPrincipalSym terms) := by
  refine isUnifSymbol_list_sum terms fun t ht ↦ ?_
  by_cases hlen : t.hPow = t.derivs.length
  · simp only [hlen, ↓reduceIte]
    have hmono : ∀ α : List (Fin d),
        IsUnifSymbol (α.length : ℝ) (fun p ↦ (α.map fun j ↦ Complex.I * (p.2 j : ℂ)).prod) := by
      intro α
      induction α with
      | nil =>
        have h1 : IsUnifSymbol (d := d) 0 (fun _ ↦ (1 : ℂ)) :=
          isUnifSymbol_ofSpatial ⟨contDiff_const, fun j ↦ ⟨1, zero_le_one, fun x ↦ by
            rcases j with _ | j
            · simp [norm_iteratedFDeriv_zero]
            · simp [iteratedFDeriv_const_of_ne]⟩⟩
        simpa using h1
      | cons j js ih =>
        have hcoord : IsUnifSymbol (d := d) 1 (fun p ↦ Complex.I * (p.2 j : ℂ)) := by
          simpa [Pi.smul_def, smul_eq_mul] using (isUnifSymbol_coord (d := d) j).smul Complex.I
        simpa [List.length_cons, Nat.cast_succ, add_comm (1 : ℝ)] using hcoord.mul ih
    have hprod := (isUnifSymbol_ofSpatial t.coeff_cb).mul (hmono t.derivs)
    simp only [zero_add] at hprod
    exact hprod.mono (by exact_mod_cast hlen ▸ hk t ht)
  · simp only [hlen, ↓reduceIte]; exact isUnifSymbol_zero _

/-- Symbol order of `diffOpIbpSym terms r q`: if every term has `t.hPow ≤ k` and `q` belongs to
`IsUnifSymbol m`, then `diffOpIbpSym terms r q` belongs to `IsUnifSymbol (m + k - r)`. -/
lemma isUnifSymbol_diffOpIbpSym {k : ℕ} (terms : List (SemiclassicalDiffTerm d))
    (hk : ∀ t ∈ terms, t.hPow ≤ k) (r : ℕ) {m : ℝ}
    {q : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ} (hq : IsUnifSymbol m q) :
    IsUnifSymbol (m + k - r) (diffOpIbpSym terms r q) := by
  refine isUnifSymbol_list_sum terms fun t ht ↦ ?_
  by_cases hle : t.hPow - t.derivs.length ≤ r
  · simp only [hle, ↓reduceIte]
    have hqt : IsUnifSymbol m (fun z ↦ q z * t.coeff z.1) := by
      simpa [add_zero] using hq.mul (isUnifSymbol_ofSpatial t.coeff_cb)
    have h1 := isUnifSymbol_ibpTerm t.derivs (r - (t.hPow - t.derivs.length)) hqt
    have hord : m + (t.derivs.length : ℝ) - ((r - (t.hPow - t.derivs.length) : ℕ) : ℝ) ≤
        m + (k : ℝ) - (r : ℝ) := by
      have hlen := t.len_le
      have htk := hk t ht
      have hcast : ((r - (t.hPow - t.derivs.length) : ℕ) : ℝ) =
          (r : ℝ) - ((t.hPow : ℝ) - (t.derivs.length : ℝ)) := by
        rw [Nat.cast_sub hle, Nat.cast_sub hlen]
      rw [hcast]
      have htk' : (t.hPow : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
      linarith
    exact h1.mono hord
  · simp only [hle, ↓reduceIte]; exact isUnifSymbol_zero _

/-- The leading (`r = 0`) integration-by-parts symbol `diffOpIbpSym terms 0 q` equals the
pointwise product `q * diffOpPrincipalSym terms`. -/
lemma diffOpIbpSym_zero (terms : List (SemiclassicalDiffTerm d))
    (q : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    diffOpIbpSym terms 0 q p = q p * diffOpPrincipalSym terms p := by
  induction terms with
  | nil => simp [diffOpIbpSym, diffOpPrincipalSym]
  | cons t ts ih =>
    simp only [diffOpIbpSym, diffOpPrincipalSym, List.map_cons, List.sum_cons, mul_add]
    congr 1
    have hiff : t.hPow - t.derivs.length ≤ 0 ↔ t.hPow = t.derivs.length := by
      have := t.len_le; omega
    by_cases h : t.hPow = t.derivs.length
    · have h' : t.hPow - t.derivs.length ≤ 0 := hiff.mpr h
      simp only [h', ↓reduceIte, Nat.zero_sub, ibpTerm_zero_apply]
      simp only [h, ↓reduceIte]
      ring
    · have h' : ¬ (t.hPow - t.derivs.length ≤ 0) := mt hiff.mp h
      simp only [h', h, ↓reduceIte, mul_zero]

/-- Open-set spatial vanishing preservation for `diffOpIbpSym`: if `q` vanishes on `U × ℝ^d` for
an open set `U`, then `diffOpIbpSym terms r q` also vanishes on `U × ℝ^d`. -/
lemma diffOpIbpSym_vanish_on_open {U : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U)
    (terms : List (SemiclassicalDiffTerm d)) (r : ℕ)
    {q : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hq : ∀ x ∈ U, ∀ ξ, q (x, ξ) = 0) (x : TauCeti.CoordinateSpace d) (hx : x ∈ U)
    (ξ : TauCeti.CoordinateSpace d) :
    diffOpIbpSym terms r q (x, ξ) = 0 := by
  unfold diffOpIbpSym
  refine List.sum_eq_zero fun z hz ↦ ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
  split_ifs with hle
  · exact ibpTerm_vanish_on_open hU t.derivs _ (fun y hy η ↦ by simp [hq y hy η]) x hx ξ
  · rfl

private lemma hasTemperateGrowth_comp_smul {a : TauCeti.CoordinateSpace d → ℂ}
    (ha : IsCbSmooth a) (h : ℝ) :
    (fun w : TauCeti.CoordinateSpace d ↦ a (h • w)).HasTemperateGrowth := by
  refine ⟨ha.1.comp (contDiff_id.const_smul h), fun k ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := ha.2 k
  refine ⟨0, |h| ^ k * C, fun w ↦ ?_⟩
  let L : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d :=
    h • ContinuousLinearMap.id ℝ _
  have hcomp : (fun y ↦ a (h • y)) = a ∘ L := rfl
  rw [hcomp, L.iteratedFDeriv_comp_right (ha.1.of_le (by exact_mod_cast le_top)) w le_rfl]
  calc ‖(iteratedFDeriv ℝ k a (L w)).compContinuousLinearMap fun _ ↦ L‖
      ≤ ‖iteratedFDeriv ℝ k a (L w)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C * |h| ^ k := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hL : ‖L‖ ≤ |h| :=
          ContinuousLinearMap.opNorm_le_bound L (abs_nonneg h) fun x ↦ by
            simp [L, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hbd (L w)) (pow_le_pow_left₀ (norm_nonneg L) hL k)
          (by positivity) hC
    _ = |h| ^ k * C * (1 + ‖w‖) ^ 0 := by simp [mul_comm]

private lemma dilateSchwartz_listCoordDerivOp (h : ℝ) (hh : 0 < h) (α : List (Fin d))
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    dilateSchwartz h hh (listCoordDerivOp α u) =
      ((h⁻¹ : ℝ) ^ α.length : ℂ) • listCoordDerivOp α (dilateSchwartz h hh u) := by
  ext w
  rw [dilateSchwartz_apply, smul_apply, smul_eq_mul, listCoordDerivOp_apply,
    listCoordDerivOp_apply]
  have hfn : (dilateSchwartz h hh u : TauCeti.CoordinateSpace d → ℂ) =
      ((h ^ ((d : ℝ) / 2) : ℝ) : ℂ) •
        (fun y ↦ (u : TauCeti.CoordinateSpace d → ℂ) (h • y)) := by
    funext y; simp [dilateSchwartz_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfn, TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
    coordinateDeriv_comp_smul (u.smooth ⊤) h α w, Complex.real_smul, ← mul_assoc, ← mul_assoc]
  have hcancel : ((h⁻¹ : ℝ) ^ α.length : ℂ) * ((h ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      ((h ^ α.length : ℝ) : ℂ) = ((h ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    have h1 : (h⁻¹ : ℂ) ^ α.length * (h : ℂ) ^ α.length = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'), one_pow]
    push_cast
    calc ((h : ℂ)⁻¹) ^ α.length * ((h ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (h : ℂ) ^ α.length
        = (((h : ℂ)⁻¹) ^ α.length * (h : ℂ) ^ α.length) *
            ((h ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by ring
      _ = ((h ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by rw [h1, one_mul]
  rw [hcancel]

private lemma dilateSchwartz_smulLeft (h : ℝ) (hh : 0 < h)
    {a : TauCeti.CoordinateSpace d → ℂ} (ha : IsCbSmooth a)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    dilateSchwartz h hh (SchwartzMap.smulLeftCLM ℂ a u) =
      SchwartzMap.smulLeftCLM ℂ (fun w ↦ a (h • w)) (dilateSchwartz h hh u) := by
  ext w
  rw [dilateSchwartz_apply, SchwartzMap.smulLeftCLM_apply_apply ha.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_comp_smul ha h),
    dilateSchwartz_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Exact finite-order IBP expansion of `fourierOpR (scaleX h q)` composed with the dilated
differential operator `diffOpApply terms h`. -/
lemma fourierOpR_scaleX_diffOpApply {k : ℕ} (terms : List (SemiclassicalDiffTerm d))
    (hk : ∀ t ∈ terms, t.hPow ≤ k) {m : ℝ}
    {q : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ} (hq : IsUnifSymbol m q)
    (h : ℝ) (hh : 0 < h) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR (scaleX h q) (dilateSchwartz h hh (diffOpApply terms h u)) ζ =
      ∑ s ∈ Finset.range (k + 1),
        (h : ℂ) ^ s * fourierOpR (scaleX h (diffOpIbpSym terms s q))
          (dilateSchwartz h hh u) ζ := by
  have hsq : IsUnifSymbol m (scaleX h q) := isUnifSymbol_scaleX hq h
  let v := dilateSchwartz h hh u
  have hterm : ∀ t : SemiclassicalDiffTerm d, t.hPow ≤ k →
      fourierOpR (scaleX h q) (dilateSchwartz h hh
        ((h : ℂ) ^ t.hPow • SchwartzMap.smulLeftCLM ℂ t.coeff (listCoordDerivOp t.derivs u))) ζ =
      ∑ s ∈ Finset.range (k + 1), (h : ℂ) ^ s *
        (if t.hPow - t.derivs.length ≤ s then
          fourierOpR (scaleX h (ibpTerm t.derivs (s - (t.hPow - t.derivs.length))
            (fun z ↦ q z * t.coeff z.1))) v ζ
        else 0) := fun t htk ↦ by
    rw [map_smul, dilateSchwartz_smulLeft h hh t.coeff_cb,
      dilateSchwartz_listCoordDerivOp h hh t.derivs u, map_smul, smul_smul,
      fourierOpR_smul_fun]
    have hpow_c : (h : ℂ) ^ t.hPow * ((h⁻¹ : ℝ) ^ t.derivs.length : ℂ) =
        (h : ℂ) ^ (t.hPow - t.derivs.length) := by
      have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      push_cast
      rw [← mul_inv_cancel_right₀ (pow_ne_zero t.derivs.length hne)
        ((h : ℂ) ^ (t.hPow - t.derivs.length)), ← pow_add,
        Nat.sub_add_cancel t.len_le, inv_pow]
    rw [hpow_c]
    have hcomb : fourierOpR (scaleX h q)
        (SchwartzMap.smulLeftCLM ℂ (fun w ↦ t.coeff (h • w)) (listCoordDerivOp t.derivs v)) ζ =
        fourierOpR (scaleX h (fun z ↦ q z * t.coeff z.1)) (listCoordDerivOp t.derivs v) ζ := by
      rw [fourierOpR_def, fourierOpR_def]
      congr 1; funext y
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_comp_smul t.coeff_cb h),
        smul_eq_mul, scaleX_apply, scaleX_apply]
      ring
    rw [hcomb]
    have hqt : IsUnifSymbol m (fun z ↦ q z * t.coeff z.1) := by
      simpa [add_zero] using hq.mul (isUnifSymbol_ofSpatial t.coeff_cb)
    rw [fourierOpR_scaleX_listCoordDerivOp t.derivs hqt h v ζ, Finset.mul_sum]
    let e := t.hPow - t.derivs.length
    have hlen_t := t.len_le
    let img := (Finset.range (t.derivs.length + 1)).image (fun r ↦ e + r)
    have hsub : img ⊆ Finset.range (k + 1) := by
      intro s hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
      rw [Finset.mem_range] at hr ⊢
      omega
    symm
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun r₁ _ r₂ _ h12 ↦ add_left_cancel h12)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hle : t.hPow - t.derivs.length ≤ e + r := Nat.le_add_right e r
      simp only [hle, ↓reduceIte, pow_add]
      have hsub' : e + r - (t.hPow - t.derivs.length) = r := Nat.add_sub_cancel_left e r
      rw [hsub']
      change (h : ℂ) ^ (t.hPow - t.derivs.length) * (h : ℂ) ^ r * _ = _
      ring
    · intro s hs hnot
      by_cases hle : t.hPow - t.derivs.length ≤ s
      · simp only [hle, ↓reduceIte]
        have hgt : t.derivs.length < s - (t.hPow - t.derivs.length) := by
          by_contra hng
          apply hnot
          refine Finset.mem_image.2 ⟨s - e, Finset.mem_range.2 (by omega), by omega⟩
        rw [ibpTerm_eq_zero_of_gt t.derivs (s - (t.hPow - t.derivs.length)) _ hgt]
        have hz : scaleX h (0 : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) = 0 :=
          rfl
        rw [hz, fourierOpR_zero_sym, mul_zero]
      · simp only [hle, ↓reduceIte, mul_zero]
  induction terms with
  | nil =>
    simp only [diffOpApply_nil, map_zero]
    have hL : fourierOpR (scaleX h q) 0 ζ = 0 := by
      rw [fourierOpR_def]; simp
    rw [hL]; symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hzero : diffOpIbpSym ([] : List (SemiclassicalDiffTerm d)) s q = 0 := by
      funext p; simp [diffOpIbpSym]
    rw [hzero]
    have hz : scaleX h (0 : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) = 0 := rfl
    rw [hz, fourierOpR_zero_sym, mul_zero]
  | cons t ts ih =>
    have ht_le : t.hPow ≤ k := hk t (List.mem_cons_self ..)
    have hts_le : ∀ t' ∈ ts, t'.hPow ≤ k := fun t' ht' ↦ hk t' (List.mem_cons_of_mem t ht')
    rw [diffOpApply_cons, map_add, fourierOpR_add_fun hsq, hterm t ht_le, ih hts_le,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_add]
    congr 1
    have hsym_t : IsUnifSymbol (m + k - s) (scaleX h (fun z ↦
        if t.hPow - t.derivs.length ≤ s then
          ibpTerm t.derivs (s - (t.hPow - t.derivs.length)) (fun p ↦ q p * t.coeff p.1) z
        else 0)) := by
      by_cases hle : t.hPow - t.derivs.length ≤ s
      · simp only [hle, ↓reduceIte]
        have hqt : IsUnifSymbol m (fun p ↦ q p * t.coeff p.1) := by
          simpa [add_zero] using hq.mul (isUnifSymbol_ofSpatial t.coeff_cb)
        have h1 := isUnifSymbol_ibpTerm t.derivs (s - (t.hPow - t.derivs.length)) hqt
        have hord : m + (t.derivs.length : ℝ) - ((s - (t.hPow - t.derivs.length) : ℕ) : ℝ) ≤
            m + (k : ℝ) - (s : ℝ) := by
          have hlen := t.len_le
          have hcast : ((s - (t.hPow - t.derivs.length) : ℕ) : ℝ) =
              (s : ℝ) - ((t.hPow : ℝ) - (t.derivs.length : ℝ)) := by
            rw [Nat.cast_sub hle, Nat.cast_sub hlen]
          rw [hcast]
          have htk' : (t.hPow : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht_le
          linarith
        exact isUnifSymbol_scaleX (h1.mono hord) h
      · simp only [hle, ↓reduceIte]; exact isUnifSymbol_scaleX (isUnifSymbol_zero _) h
    have hsym_ts : IsUnifSymbol (m + k - s) (scaleX h (diffOpIbpSym ts s q)) :=
      isUnifSymbol_scaleX (isUnifSymbol_diffOpIbpSym ts hts_le s hq) h
    have hsplit : scaleX h (diffOpIbpSym (t :: ts) s q) =
        scaleX h (fun z ↦ if t.hPow - t.derivs.length ≤ s then
            ibpTerm t.derivs (s - (t.hPow - t.derivs.length)) (fun p ↦ q p * t.coeff p.1) z
          else 0) + scaleX h (diffOpIbpSym ts s q) := by
      funext p; simp [scaleX_apply, diffOpIbpSym]
    rw [hsplit, fourierOpR_add_sym _ _ hsym_t hsym_ts v ζ]
    by_cases hle : t.hPow - t.derivs.length ≤ s
    · simp only [hle, ↓reduceIte]; rfl
    · simp only [hle, ↓reduceIte]
      have hz : scaleX h (fun _ : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦ (0 : ℂ)) =
          0 := rfl
      rw [hz, fourierOpR_zero_sym]

/-- Exact `ℓ`-th term `q_ℓ` of the finite left parametrix for `diffOpApply terms h`. -/
@[expose] def parametrixSym (terms : List (SemiclassicalDiffTerm d)) (k : ℕ)
    (χtilde : TauCeti.CoordinateSpace d → ℝ)
    (e : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) :
    ℕ → TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ
  | 0 => fun z ↦ (χtilde z.1 : ℂ) * e z
  | ℓ + 1 =>
    fun z ↦ -(∑ r ∈ Finset.range (min (ℓ + 1) k),
      diffOpIbpSym terms (r + 1) (parametrixSym terms k χtilde e (ℓ - r)) z) * e z

private lemma isUnifSymbol_parametrixSym {k : ℕ} (terms : List (SemiclassicalDiffTerm d))
    (hk : ∀ t ∈ terms, t.hPow ≤ k)
    {χtilde : TauCeti.CoordinateSpace d → ℝ} (hχt : IsCbSmooth (fun x ↦ (χtilde x : ℂ)))
    {e : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ} (he : IsUnifSymbol (-k : ℝ) e) :
    ∀ ℓ : ℕ, IsUnifSymbol (-(k : ℝ) - ℓ) (parametrixSym terms k χtilde e ℓ) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    rcases ℓ with _ | ℓ
    · have h1 := (isUnifSymbol_ofSpatial hχt).mul he
      simpa [parametrixSym] using h1
    · have hsum : IsUnifSymbol (-(ℓ + 1 : ℕ) : ℝ) (fun z ↦
          ∑ r ∈ Finset.range (min (ℓ + 1) k),
            diffOpIbpSym terms (r + 1) (parametrixSym terms k χtilde e (ℓ - r)) z) := by
        refine isUnifSymbol_finset_sum fun r hr ↦ ?_
        have hlt : ℓ - r < ℓ + 1 := by omega
        have h1 := isUnifSymbol_diffOpIbpSym terms hk (r + 1) (ih (ℓ - r) hlt)
        have hlr : r ≤ ℓ := by
          rw [Finset.mem_range] at hr
          have := Nat.lt_of_lt_of_le hr (min_le_left _ _)
          omega
        have hord : (-(k : ℝ) - ((ℓ - r : ℕ) : ℝ)) + (k : ℝ) - ((r + 1 : ℕ) : ℝ) =
            -((ℓ + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hlr]; push_cast; ring
        rwa [hord] at h1
      have hprod := hsum.neg.mul he
      have hord : -((ℓ + 1 : ℕ) : ℝ) + -(k : ℝ) = -(k : ℝ) - ((ℓ + 1 : ℕ) : ℝ) := by ring
      rw [hord] at hprod
      simpa [parametrixSym] using hprod

private lemma parametrixSym_vanish_off_tsupport (terms : List (SemiclassicalDiffTerm d)) (k : ℕ)
    (χtilde : TauCeti.CoordinateSpace d → ℝ)
    (e : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) :
    ∀ ℓ : ℕ, ∀ x ∈ (tsupport χtilde)ᶜ, ∀ ξ,
      parametrixSym terms k χtilde e ℓ (x, ξ) = 0 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro x hx ξ
    rcases ℓ with _ | ℓ
    · have h0 : χtilde x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [parametrixSym, h0]
    · simp only [parametrixSym]
      have hsum : ∑ r ∈ Finset.range (min (ℓ + 1) k),
          diffOpIbpSym terms (r + 1) (parametrixSym terms k χtilde e (ℓ - r)) (x, ξ) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        exact diffOpIbpSym_vanish_on_open (isClosed_tsupport χtilde).isOpen_compl terms (r + 1)
          (ih (ℓ - r) (by omega)) x hx ξ
      rw [hsum, neg_zero, zero_mul]

private lemma fourierOpR_scaleX_parametrixSym_mul_cutoff
    (terms : List (SemiclassicalDiffTerm d)) (k : ℕ)
    {χtilde χhat : TauCeti.CoordinateSpace d → ℝ}
    (hχh : IsCbSmooth (fun x ↦ (χhat x : ℂ)))
    (hχ_nest : ∀ x ∈ tsupport χtilde, χhat x = 1)
    (e : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (ℓ : ℕ) (h : ℝ) (hh : 0 < h) (w : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (ζ : TauCeti.CoordinateSpace d) :
    fourierOpR (scaleX h (parametrixSym terms k χtilde e ℓ)) (dilateSchwartz h hh w) ζ =
      fourierOpR (scaleX h (parametrixSym terms k χtilde e ℓ))
        (dilateSchwartz h hh (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χhat x : ℂ)) w)) ζ := by
  rw [fourierOpR_def, fourierOpR_def]
  congr 1; funext y
  rw [dilateSchwartz_smulLeft h hh hχh w,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_comp_smul hχh h),
    smul_eq_mul, scaleX_apply]
  by_cases hy : h • y ∈ tsupport χtilde
  · rw [hχ_nest (h • y) hy, Complex.ofReal_one, one_mul]
  · rw [parametrixSym_vanish_off_tsupport terms k χtilde e ℓ (h • y) hy ((2 * π) • ζ),
      mul_zero, zero_mul, zero_mul]

/-- **Local Semiclassical Elliptic Regularity Estimate (Cutoff Form)** via exact finite $M$-step
left parametrix: if $P_h = \mathrm{diffOpApply}\,\mathrm{terms}\,h$ has order $\le k$ and its
semiclassical principal symbol $p(x, \xi)$ satisfies $|p(x, \xi)| \ge c_0 (1 + \|\xi\|^2)^{k/2}$
on $\mathrm{tsupport}\, \hat{\chi}$ (where $0 \le \hat{\chi} \le 1$ and $\hat{\chi} = 1$ on
$\mathrm{tsupport}\, \tilde{\chi}$), then for every $s, N \in \mathbb{R}$ and $K \in \mathbb{N}$
there exists $C \ge 0$ such that for all $h \in (0, 1]$ and
$u \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$,
$$
  \|\tilde{\chi} u\|_{H_h^s}
  \le C \|\hat{\chi} P_h u\|_{H_h^{s - k}} + C h^K \|u\|_{H_h^{-N}}.
$$ -/
theorem local_semiclassical_parametrix_estimate_cutoff {k : ℕ}
    (terms : List (SemiclassicalDiffTerm d)) (hk : ∀ t ∈ terms, t.hPow ≤ k)
    {χtilde χhat : TauCeti.CoordinateSpace d → ℝ}
    (hχt : IsCbSmooth (fun x ↦ (χtilde x : ℂ)))
    (hχh : IsCbSmooth (fun x ↦ (χhat x : ℂ)))
    (hχh_01 : ∀ x, 0 ≤ χhat x ∧ χhat x ≤ 1)
    (hχ_nest : ∀ x ∈ tsupport χtilde, χhat x = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hell : ∀ x ∈ tsupport χhat, ∀ ξ : TauCeti.CoordinateSpace d,
      c₀ * (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) ≤ ‖diffOpPrincipalSym terms (x, ξ)‖)
    (s N : ℝ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖semiclassicalSobolevLp h s
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χtilde x : ℂ)) u)‖ ≤
        C * ‖semiclassicalSobolevLp h (s - k)
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χhat x : ℂ)) (diffOpApply terms h u))‖ +
          C * h ^ K * ‖semiclassicalSobolevLp h (-N) u‖ := by
  let p := diffOpPrincipalSym terms
  have hp : IsUnifSymbol (k : ℝ) p := isUnifSymbol_diffOpPrincipalSym terms hk
  let B : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ := fun z ↦
    (χhat z.1 : ℂ) * (starRingEnd ℂ (p z) * p z) +
      ((1 - χhat z.1 : ℝ) : ℂ) * (((1 + ‖z.2‖ ^ 2) ^ ((2 * k : ℝ) / 2) : ℝ) : ℂ)
  have h1mχ : IsCbSmooth (fun x ↦ ((1 - χhat x : ℝ) : ℂ)) := by
    have hconst : IsCbSmooth (fun _ : TauCeti.CoordinateSpace d ↦ (1 : ℂ)) :=
      ⟨contDiff_const, fun j ↦ ⟨1, zero_le_one, fun x ↦ by
        rcases j with _ | j
        · simp [norm_iteratedFDeriv_zero]
        · simp [iteratedFDeriv_const_of_ne]⟩⟩
    have heq : (fun x ↦ ((1 - χhat x : ℝ) : ℂ)) =
        (fun _ ↦ (1 : ℂ)) - (fun x ↦ (χhat x : ℂ)) := by
      funext x; simp
    rw [heq]
    refine ⟨hconst.1.sub hχh.1, fun j ↦ ?_⟩
    obtain ⟨C1, hC1, h1⟩ := hconst.2 j
    obtain ⟨C2, hC2, h2⟩ := hχh.2 j
    refine ⟨C1 + C2, add_nonneg hC1 hC2, fun x ↦ ?_⟩
    rw [iteratedFDeriv_sub (hconst.1.of_le (by simp)) (hχh.1.of_le (by simp))]
    exact (norm_sub_le _ _).trans (add_le_add (h1 x) (h2 x))
  have hB_sym : IsUnifSymbol (2 * k : ℝ) B := by
    have h1 : IsUnifSymbol (2 * k : ℝ) (fun z ↦ (χhat z.1 : ℂ) * (starRingEnd ℂ (p z) * p z)) := by
      have hp2 : IsUnifSymbol ((k : ℝ) + (k : ℝ)) (fun z ↦ starRingEnd ℂ (p z) * p z) :=
        hp.conj.mul hp
      have hmul := (isUnifSymbol_ofSpatial hχh).mul hp2
      have hord : (0 : ℝ) + ((k : ℝ) + (k : ℝ)) = (2 * k : ℝ) := by ring
      rwa [hord] at hmul
    have h2 : IsUnifSymbol (2 * k : ℝ) (fun z ↦
        ((1 - χhat z.1 : ℝ) : ℂ) * (((1 + ‖z.2‖ ^ 2) ^ ((2 * k : ℝ) / 2) : ℝ) : ℂ)) := by
      have hbr : IsUnifSymbol (2 * k : ℝ)
          (fun z : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
            (((1 + ‖z.2‖ ^ 2) ^ ((2 * k : ℝ) / 2) : ℝ) : ℂ)) := by
        simpa using isUnifSymbol_bracketPow (d := d) one_ne_zero (2 * k : ℝ)
      simpa [zero_add] using (isUnifSymbol_ofSpatial h1mχ).mul hbr
    exact h1.add h2
  have hB_low : ∀ x ξ, min (c₀ ^ 2) 1 * (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2) ≤ ‖B (x, ξ)‖ := by
    intro x ξ
    have hreal : B (x, ξ) =
        (((χhat x * ‖p (x, ξ)‖ ^ 2 +
          (1 - χhat x) * (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2)) : ℝ) : ℂ) := by
      dsimp only [B]
      have hst : starRingEnd ℂ (p (x, ξ)) * p (x, ξ) = ((‖p (x, ξ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hst]; push_cast; ring
    have h01 := hχh_01 x
    have hnn : 0 ≤ χhat x * ‖p (x, ξ)‖ ^ 2 + (1 - χhat x) * (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2) :=
      add_nonneg (mul_nonneg h01.1 (sq_nonneg _))
        (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
    have hpow2 : ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    by_cases hx : x ∈ tsupport χhat
    · have hp_sq : c₀ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2) ≤ ‖p (x, ξ)‖ ^ 2 := by
        have h1 := hell x hx ξ
        have h2 := mul_self_le_mul_self (by positivity) h1
        rw [← sq, ← sq, mul_pow, hpow2] at h2
        exact h2
      have hmin1 : min (c₀ ^ 2) 1 ≤ c₀ ^ 2 := min_le_left _ _
      have hmin2 : min (c₀ ^ 2) 1 ≤ 1 := min_le_right _ _
      have hbr_nn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
      have hχ_nn : 0 ≤ χhat x := h01.1
      have h1m : 0 ≤ 1 - χhat x := sub_nonneg.mpr h01.2
      calc min (c₀ ^ 2) 1 * (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2)
          = χhat x * (min (c₀ ^ 2) 1 * (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2)) +
              (1 - χhat x) * (min (c₀ ^ 2) 1 * (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2)) := by ring
        _ ≤ χhat x * (c₀ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2)) +
              (1 - χhat x) * (1 * (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2)) := by gcongr
        _ ≤ χhat x * ‖p (x, ξ)‖ ^ 2 + (1 - χhat x) * (1 + ‖ξ‖ ^ 2) ^ ((2 * k : ℝ) / 2) := by
              rw [one_mul]; gcongr
    · have h0 : χhat x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [h0, zero_mul, zero_add, sub_zero, one_mul]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (min_le_right _ _)
  have hB_inv : IsUnifSymbol (-(2 * k : ℝ)) (fun z ↦ (B z)⁻¹) :=
    hB_sym.inv_of_lower_bound (lt_min (sq_pos_of_pos hc₀) zero_lt_one) hB_low
  let e : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ :=
    fun z ↦ starRingEnd ℂ (p z) * (B z)⁻¹
  have he_sym : IsUnifSymbol (-k : ℝ) e := by
    have h1 := hp.conj.mul hB_inv
    have hord : (k : ℝ) + -(2 * k : ℝ) = -(k : ℝ) := by ring
    rwa [hord] at h1
  have he_inv : ∀ x ∈ tsupport χtilde, ∀ ξ, e (x, ξ) * p (x, ξ) = 1 := fun x hx ξ ↦ by
    have h1 : χhat x = 1 := hχ_nest x hx
    have hB_eq : B (x, ξ) = starRingEnd ℂ (p (x, ξ)) * p (x, ξ) := by
      simp [B, h1]
    have hB_ne : B (x, ξ) ≠ 0 := by
      have hpos : 0 < ‖B (x, ξ)‖ := lt_of_lt_of_le
        (mul_pos (lt_min (sq_pos_of_pos hc₀) zero_lt_one) (Real.rpow_pos_of_pos (by positivity) _))
        (hB_low x ξ)
      exact norm_pos_iff.mp hpos
    dsimp only [e]
    calc starRingEnd ℂ (p (x, ξ)) * (B (x, ξ))⁻¹ * p (x, ξ)
        = (starRingEnd ℂ (p (x, ξ)) * p (x, ξ)) * (B (x, ξ))⁻¹ := by ring
      _ = B (x, ξ) * (B (x, ξ))⁻¹ := by rw [hB_eq]
      _ = 1 := mul_inv_cancel₀ hB_ne
  let M : ℕ := max 1 (max K ⌈s + N⌉₊)
  have hM_pos : 1 ≤ M := le_max_left _ _
  have hM_K : K ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_sN : s + N ≤ (M : ℝ) :=
    (Nat.le_ceil (s + N)).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  let q := parametrixSym terms k χtilde e
  have hq_sym : ∀ ℓ : ℕ, IsUnifSymbol (-(k : ℝ) - ℓ) (q ℓ) :=
    isUnifSymbol_parametrixSym terms hk hχt he_sym
  have hq0_p : ∀ z, diffOpIbpSym terms 0 (q 0) z = (χtilde z.1 : ℂ) := fun z ↦ by
    rw [diffOpIbpSym_zero]
    dsimp only [q]
    rw [parametrixSym]
    change (χtilde z.1 : ℂ) * e z * p z = (χtilde z.1 : ℂ)
    by_cases hz : z.1 ∈ tsupport χtilde
    · rw [mul_assoc, he_inv z.1 hz z.2, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul, zero_mul]
  have hqt_cancel : ∀ ℓ : ℕ, ∀ z,
      diffOpIbpSym terms 0 (q (ℓ + 1)) z +
        ∑ r ∈ Finset.range (min (ℓ + 1) k), diffOpIbpSym terms (r + 1) (q (ℓ - r)) z = 0 := by
    intro ℓ z
    rw [diffOpIbpSym_zero]
    dsimp only [q]
    rw [parametrixSym]
    change -(∑ r ∈ Finset.range (min (ℓ + 1) k),
      diffOpIbpSym terms (r + 1) (parametrixSym terms k χtilde e (ℓ - r)) z) * e z * p z +
        ∑ r ∈ Finset.range (min (ℓ + 1) k),
          diffOpIbpSym terms (r + 1) (parametrixSym terms k χtilde e (ℓ - r)) z = 0
    by_cases hz : z.1 ∈ tsupport χtilde
    · rw [mul_assoc, he_inv z.1 hz z.2, mul_one, neg_add_cancel]
    · have hS0 : ∑ r ∈ Finset.range (min (ℓ + 1) k),
          diffOpIbpSym terms (r + 1) (parametrixSym terms k χtilde e (ℓ - r)) z = 0 :=
        Finset.sum_eq_zero fun r _ ↦
          diffOpIbpSym_vanish_on_open (isClosed_tsupport χtilde).isOpen_compl terms (r + 1)
            (parametrixSym_vanish_off_tsupport terms k χtilde e (ℓ - r)) z.1 hz z.2
      rw [hS0, neg_zero, zero_mul, zero_mul, add_zero]
  -- Sobolev bounds for LHS parametrix terms `q ℓ` (`ℓ < M`) and RHS remainder terms (`ℓ + r ≥ M`)
  choose CL hCL_nn hCL_bd using fun ℓ : Fin M ↦
    exists_fourierOpR_sobolev_bound (s - k) (-k : ℝ)
      ((hq_sym ℓ.val).mono (by linarith : -(k : ℝ) - (ℓ.val : ℝ) ≤ -(k : ℝ)))
  have hrem_sym : ∀ ℓ : Fin M, ∀ r : Fin (k + 1), M ≤ ℓ.val + r.val →
      IsUnifSymbol (-(s + N)) (diffOpIbpSym terms r.val (q ℓ.val)) := fun ℓ r hge ↦ by
    have h1 := isUnifSymbol_diffOpIbpSym terms hk r.val (hq_sym ℓ.val)
    have hord : -(k : ℝ) - (ℓ.val : ℝ) + (k : ℝ) - (r.val : ℝ) ≤ -(s + N) := by
      have hge' : (M : ℝ) ≤ (ℓ.val : ℝ) + (r.val : ℝ) := by exact_mod_cast hge
      linarith
    exact h1.mono hord
  let remSym : Fin M → Fin (k + 1) →
      TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ := fun ℓ r ↦
    if M ≤ ℓ.val + r.val then diffOpIbpSym terms r.val (q ℓ.val) else 0
  have hremSym_is : ∀ ℓ : Fin M, ∀ r : Fin (k + 1), IsUnifSymbol (-(s + N)) (remSym ℓ r) :=
    fun ℓ r ↦ by
      dsimp only [remSym]
      split_ifs with hge
      · exact hrem_sym ℓ r hge
      · exact isUnifSymbol_zero _
  choose CR hCR_nn hCR_bd using fun (ℓ : Fin M) (r : Fin (k + 1)) ↦
    exists_fourierOpR_sobolev_bound (-N) (-(s + N)) (hremSym_is ℓ r)
  let C1 : ℝ := ∑ ℓ : Fin M, CL ℓ
  let C2 : ℝ := ∑ ℓ : Fin M, ∑ r : Fin (k + 1), CR ℓ r
  let C : ℝ := max C1 C2
  have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun ℓ _ ↦ hCL_nn ℓ
  have hC2_nn : 0 ≤ C2 :=
    Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun r _ ↦ hCR_nn ℓ r
  refine ⟨C, le_max_of_le_left hC1_nn, fun h hh u ↦ ?_⟩
  let v := dilateSchwartz h hh.1 u
  let vw := dilateSchwartz h hh.1
    (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χhat x : ℂ)) (diffOpApply terms h u))
  -- Exact algebraic identity for every `ζ`
  have halg : ∀ ζ : TauCeti.CoordinateSpace d,
      𝓕 (dilateSchwartz h hh.1 (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χtilde x : ℂ)) u)) ζ =
        (∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val * fourierOpR (scaleX h (q ℓ.val)) vw ζ) -
        ∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          (if M ≤ ℓ.val + r.val then
            (h : ℂ) ^ (ℓ.val + r.val) * fourierOpR (scaleX h (remSym ℓ r)) v ζ
          else 0) := fun ζ ↦ by
    have hL_eq : ∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val * fourierOpR (scaleX h (q ℓ.val)) vw ζ =
        ∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          (h : ℂ) ^ (ℓ.val + r.val) *
            fourierOpR (scaleX h (diffOpIbpSym terms r.val (q ℓ.val))) v ζ := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← fourierOpR_scaleX_parametrixSym_mul_cutoff terms k hχh hχ_nest e ℓ.val h hh.1
          (diffOpApply terms h u) ζ,
        fourierOpR_scaleX_diffOpApply terms hk (hq_sym ℓ.val) h hh.1 u ζ,
        Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add]; ring
    have hsplit : (∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          (h : ℂ) ^ (ℓ.val + r.val) *
            fourierOpR (scaleX h (diffOpIbpSym terms r.val (q ℓ.val))) v ζ) =
        (∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          if ℓ.val + r.val < M then
            (h : ℂ) ^ (ℓ.val + r.val) *
              fourierOpR (scaleX h (diffOpIbpSym terms r.val (q ℓ.val))) v ζ
          else 0) +
        (∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          if M ≤ ℓ.val + r.val then
            (h : ℂ) ^ (ℓ.val + r.val) * fourierOpR (scaleX h (remSym ℓ r)) v ζ
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hlt : ℓ.val + r.val < M
      · have hnot : ¬ M ≤ ℓ.val + r.val := by omega
        simp only [hlt, hnot, ↓reduceIte, add_zero]
      · have hge : M ≤ ℓ.val + r.val := by omega
        simp only [remSym, hlt, hge, ↓reduceIte, zero_add]
    -- Group the `< M` double sum by diagonal `t = ℓ + r ∈ Fin M`
    have hlow_eq : (∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          if ℓ.val + r.val < M then
            (h : ℂ) ^ (ℓ.val + r.val) *
              fourierOpR (scaleX h (diffOpIbpSym terms r.val (q ℓ.val))) v ζ
          else 0) =
        𝓕 (dilateSchwartz h hh.1 (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χtilde x : ℂ)) u)) ζ := by
      have hdiag : (∑ ℓ : Fin M, ∑ r : Fin (k + 1),
            if ℓ.val + r.val < M then
              (h : ℂ) ^ (ℓ.val + r.val) *
                fourierOpR (scaleX h (diffOpIbpSym terms r.val (q ℓ.val))) v ζ
            else 0) =
          ∑ t : Fin M, (h : ℂ) ^ t.val *
            ∑ r ∈ Finset.range (min t.val k + 1),
              fourierOpR (scaleX h (diffOpIbpSym terms r (q (t.val - r)))) v ζ := by
        -- Expand by indicator `t.val = ℓ.val + r.val`
        have h1 : ∀ (ℓ : Fin M) (r : Fin (k + 1)),
            (if ℓ.val + r.val < M then
              (h : ℂ) ^ (ℓ.val + r.val) *
                fourierOpR (scaleX h (diffOpIbpSym terms r.val (q ℓ.val))) v ζ
            else 0) =
            ∑ t : Fin M, if t.val = ℓ.val + r.val then
              (h : ℂ) ^ t.val *
                fourierOpR (scaleX h (diffOpIbpSym terms r.val (q ℓ.val))) v ζ
            else 0 := fun ℓ r ↦ by
          by_cases hlt : ℓ.val + r.val < M
          · simp only [hlt, ↓reduceIte]
            let t₀ : Fin M := ⟨ℓ.val + r.val, hlt⟩
            rw [Finset.sum_eq_single t₀]
            · simp [t₀]
            · intro t _ hne
              have hne' : t.val ≠ ℓ.val + r.val := fun h' ↦ hne (Fin.ext h')
              simp only [hne', ↓reduceIte]
            · intro hnot; exact absurd (Finset.mem_univ t₀) hnot
          · simp only [hlt, ↓reduceIte]; symm
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            have hne' : t.val ≠ ℓ.val + r.val := by omega
            simp only [hne', ↓reduceIte]
        simp_rw [h1]
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (k + 1)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        have h2 : ∀ r : Fin (k + 1),
            (∑ ℓ : Fin M, if t.val = ℓ.val + r.val then
              (h : ℂ) ^ t.val *
                fourierOpR (scaleX h (diffOpIbpSym terms r.val (q ℓ.val))) v ζ
            else 0) =
            if r.val ≤ t.val then
              (h : ℂ) ^ t.val *
                fourierOpR (scaleX h (diffOpIbpSym terms r.val (q (t.val - r.val)))) v ζ
            else 0 := fun r ↦ by
          by_cases hr : r.val ≤ t.val
          · simp only [hr, ↓reduceIte]
            let ℓ₀ : Fin M := ⟨t.val - r.val, by omega⟩
            rw [Finset.sum_eq_single ℓ₀]
            · have heq : t.val = ℓ₀.val + r.val := by dsimp only [ℓ₀]; omega
              simp only [heq, ↓reduceIte, Nat.add_sub_cancel]
            · intro ℓ _ hne
              have hne' : t.val ≠ ℓ.val + r.val :=
                fun h' ↦ hne (Fin.ext (by dsimp only [ℓ₀]; omega))
              simp only [hne', ↓reduceIte]
            · intro hnot; exact absurd (Finset.mem_univ ℓ₀) hnot
          · simp only [hr, ↓reduceIte]
            refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
            have hne' : t.val ≠ ℓ.val + r.val := by omega
            simp only [hne', ↓reduceIte]
        simp_rw [h2]
        rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
          if r ≤ t.val then
            (h : ℂ) ^ t.val *
              fourierOpR (scaleX h (diffOpIbpSym terms r (q (t.val - r)))) v ζ
          else 0)]
        have hsub : Finset.range (min t.val k + 1) ⊆ Finset.range (k + 1) :=
          Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hle : r ≤ t.val := by omega
          simp only [hle, ↓reduceIte]
        · intro r hr hnot
          rw [Finset.mem_range] at hr hnot
          have hgt : ¬ r ≤ t.val := by omega
          simp only [hgt, ↓reduceIte]
      rw [hdiag]
      -- Only `t = 0` survives!
      let t0 : Fin M := ⟨0, hM_pos⟩
      rw [Finset.sum_eq_single t0]
      · simp only [t0, pow_zero, one_mul, Nat.zero_min, zero_add, Finset.range_one,
          Finset.sum_singleton, Nat.sub_zero]
        have hfun : scaleX h (diffOpIbpSym terms 0 (q 0)) =
            fun z ↦ (χtilde (h • z.1) : ℂ) := by
          funext z; rw [scaleX_apply, hq0_p]
        rw [hfun, dilateSchwartz_smulLeft h hh.1 hχt]
        have hcb : IsCbSmooth (fun w ↦ (χtilde (h • w) : ℂ)) := by
          refine ⟨hχt.1.comp (contDiff_id.const_smul h), fun j ↦ ?_⟩
          obtain ⟨C0, hC0, hbd0⟩ := hχt.2 j
          refine ⟨|h| ^ j * C0, by positivity, fun w ↦ ?_⟩
          let L : TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d :=
            h • ContinuousLinearMap.id ℝ _
          have hcomp : (fun y ↦ (χtilde (h • y) : ℂ)) = (fun y ↦ (χtilde y : ℂ)) ∘ L := rfl
          rw [hcomp, L.iteratedFDeriv_comp_right (hχt.1.of_le (by exact_mod_cast le_top)) w le_rfl]
          calc ‖(iteratedFDeriv ℝ j (fun y ↦ (χtilde y : ℂ)) (L w)).compContinuousLinearMap
                fun _ ↦ L‖
              ≤ ‖iteratedFDeriv ℝ j (fun y ↦ (χtilde y : ℂ)) (L w)‖ * ∏ _ : Fin j, ‖L‖ :=
                ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
            _ ≤ C0 * |h| ^ j := by
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                have hL : ‖L‖ ≤ |h| :=
                  ContinuousLinearMap.opNorm_le_bound L (abs_nonneg h) fun x ↦ by
                    simp [L, norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (hbd0 (L w)) (pow_le_pow_left₀ (norm_nonneg L) hL j)
                  (by positivity) hC0
            _ = |h| ^ j * C0 := mul_comm _ _
        exact fourierOpR_ofSpatial hcb v ζ
      · intro t _ hne
        have ht_pos : 0 < t.val := Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz)
        obtain ⟨ℓ, hℓ⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
        have hzero_sum : ∑ r ∈ Finset.range (min t.val k + 1),
            fourierOpR (scaleX h (diffOpIbpSym terms r (q (t.val - r)))) v ζ = 0 := by
          have hsym_r : ∀ r ∈ Finset.range (min t.val k + 1),
              IsUnifSymbol (-(t.val : ℝ)) (scaleX h (diffOpIbpSym terms r (q (t.val - r)))) :=
            fun r hr ↦ by
              have hle : r ≤ t.val := by
                rw [Finset.mem_range] at hr; omega
              have h1 := isUnifSymbol_diffOpIbpSym terms hk r (hq_sym (t.val - r))
              have hord : -(k : ℝ) - ((t.val - r : ℕ) : ℝ) + (k : ℝ) - (r : ℝ) = -(t.val : ℝ) := by
                rw [Nat.cast_sub hle]; ring
              rw [hord] at h1
              exact isUnifSymbol_scaleX h1 h
          have hsum_op : ∑ r ∈ Finset.range (min t.val k + 1),
                fourierOpR (scaleX h (diffOpIbpSym terms r (q (t.val - r)))) v ζ =
              fourierOpR (fun z ↦ ∑ r ∈ Finset.range (min t.val k + 1),
                scaleX h (diffOpIbpSym terms r (q (t.val - r))) z) v ζ := by
            let sset := Finset.range (min t.val k + 1)
            suffices ∀ s' : Finset ℕ, s' ⊆ sset →
                ∑ r ∈ s', fourierOpR (scaleX h (diffOpIbpSym terms r (q (t.val - r)))) v ζ =
                fourierOpR (fun z ↦ ∑ r ∈ s',
                  scaleX h (diffOpIbpSym terms r (q (t.val - r))) z) v ζ from
              this sset Finset.Subset.rfl
            intro s' hs'
            induction s' using Finset.cons_induction with
            | empty =>
              simp only [Finset.sum_empty]
              exact (fourierOpR_zero_sym v ζ).symm
            | cons a s' ha ihs =>
              have ha_mem : a ∈ sset := hs' (Finset.mem_cons_self a s')
              have hs'_sub : s' ⊆ sset := fun x hx ↦ hs' (Finset.mem_cons_of_mem hx)
              rw [Finset.sum_cons, ihs hs'_sub]
              have hfun : (fun z ↦ ∑ r ∈ Finset.cons a s' ha,
                    scaleX h (diffOpIbpSym terms r (q (t.val - r))) z) =
                  scaleX h (diffOpIbpSym terms a (q (t.val - a))) +
                    (fun z ↦ ∑ r ∈ s', scaleX h (diffOpIbpSym terms r (q (t.val - r))) z) := by
                funext z; rw [Finset.sum_cons]; rfl
              rw [hfun, fourierOpR_add_sym _ _ (hsym_r a ha_mem)
                (isUnifSymbol_finset_sum fun x hx ↦ hsym_r x (hs'_sub hx)) v ζ]
          rw [hsum_op]
          have hfn_zero : (fun z ↦ ∑ r ∈ Finset.range (min t.val k + 1),
              scaleX h (diffOpIbpSym terms r (q (t.val - r))) z) = 0 := by
            funext z
            rw [hℓ, Finset.sum_range_succ', Nat.sub_zero, add_comm]
            have h1 := hqt_cancel ℓ (h • z.1, z.2)
            simpa [scaleX_apply, Nat.succ_sub_succ] using h1
          rw [hfn_zero, fourierOpR_zero_sym]
        rw [hzero_sum, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ t0) hnot
    rw [hL_eq, hsplit, hlow_eq, add_sub_cancel_right]
  -- Assemble the `L²` bound from `hCL_bd`, `hCR_bd`, and `halg`
  choose fL hfL_ae hfL_norm using fun ℓ : Fin M ↦
    hCL_bd ℓ h hh vw
  choose fR hfR_ae hfR_norm using fun (ℓ : Fin M) (r : Fin (k + 1)) ↦
    hCR_bd ℓ r h hh v
  have lp_coeFn_sum : ∀ {ι : Type} (s' : Finset ι)
      (g : ι → Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))),
      ((∑ i ∈ s', g i : Lp ℂ 2 volume) : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
        fun ζ ↦ ∑ i ∈ s', (g i : TauCeti.CoordinateSpace d → ℂ) ζ := by
    intro ι s' g
    classical
    induction s' using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 volume
    | insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s', g i), ih] with ζ hadd hsum
      rw [hadd, Pi.add_apply, hsum]
  have hLHS_ae : (sobolevLp s (dilateSchwartz h hh.1
        (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χtilde x : ℂ)) u)) :
      TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
      (((∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val • fL ℓ) -
        ∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0) :
        Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
      TauCeti.CoordinateSpace d → ℂ) := by
    have hL_sum : ((∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val • fL ℓ : Lp ℂ 2 volume) :
        TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
        fun ζ ↦ ∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val * (fL ℓ : TauCeti.CoordinateSpace d → ℂ) ζ := by
      have hs := lp_coeFn_sum Finset.univ (fun ℓ : Fin M ↦ (h : ℂ) ^ ℓ.val • fL ℓ)
      have hsm : ∀ᵐ ζ ∂volume, ∀ ℓ : Fin M,
          (((h : ℂ) ^ ℓ.val • fL ℓ : Lp ℂ 2 volume) : TauCeti.CoordinateSpace d → ℂ) ζ =
          (h : ℂ) ^ ℓ.val * (fL ℓ : TauCeti.CoordinateSpace d → ℂ) ζ :=
        ae_all_iff.2 fun ℓ ↦ Lp.coeFn_smul ((h : ℂ) ^ ℓ.val) (fL ℓ)
      filter_upwards [hs, hsm] with ζ h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun ℓ _ ↦ h2 ℓ
    have hR_sum : ((∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0) :
          Lp ℂ 2 volume) : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
        fun ζ ↦ ∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          (if M ≤ ℓ.val + r.val then
            (h : ℂ) ^ (ℓ.val + r.val) * (fR ℓ r : TauCeti.CoordinateSpace d → ℂ) ζ
          else 0) := by
      have hs1 := lp_coeFn_sum Finset.univ (fun ℓ : Fin M ↦ ∑ r : Fin (k + 1),
        (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0))
      have hinner : ∀ᵐ ζ ∂volume, ∀ ℓ : Fin M,
          ((∑ r : Fin (k + 1),
            (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0) :
            Lp ℂ 2 volume) : TauCeti.CoordinateSpace d → ℂ) ζ =
          ∑ r : Fin (k + 1), (if M ≤ ℓ.val + r.val then
            (h : ℂ) ^ (ℓ.val + r.val) * (fR ℓ r : TauCeti.CoordinateSpace d → ℂ) ζ
          else 0) := ae_all_iff.2 fun ℓ ↦ by
        have hs2 := lp_coeFn_sum Finset.univ (fun r : Fin (k + 1) ↦
          (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0))
        have hif : ∀ᵐ ζ ∂volume, ∀ r : Fin (k + 1),
            ((if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0 :
              Lp ℂ 2 volume) : TauCeti.CoordinateSpace d → ℂ) ζ =
            if M ≤ ℓ.val + r.val then
              (h : ℂ) ^ (ℓ.val + r.val) * (fR ℓ r : TauCeti.CoordinateSpace d → ℂ) ζ
            else 0 := ae_all_iff.2 fun r ↦ by
          by_cases hge : M ≤ ℓ.val + r.val
          · simp only [hge, ↓reduceIte]; exact Lp.coeFn_smul ((h : ℂ) ^ (ℓ.val + r.val)) (fR ℓ r)
          · simp only [hge, ↓reduceIte]; exact Lp.coeFn_zero ℂ 2 volume
        filter_upwards [hs2, hif] with ζ ha hb'
        rw [ha]; exact Finset.sum_congr rfl fun r _ ↦ hb' r
      filter_upwards [hs1, hinner] with ζ ha hb'
      rw [ha]; exact Finset.sum_congr rfl fun ℓ _ ↦ hb' ℓ
    have hL_ae_all : ∀ᵐ ζ ∂volume, ∀ ℓ : Fin M,
        (fL ℓ : TauCeti.CoordinateSpace d → ℂ) ζ =
          (((1 + ‖ζ‖ ^ 2) ^ (((s - k) - (-k : ℝ)) / 2) : ℝ) : ℂ) *
            fourierOpR (scaleX h (q ℓ.val)) vw ζ :=
      ae_all_iff.2 hfL_ae
    have hR_ae_all : ∀ᵐ ζ ∂volume, ∀ ℓ : Fin M, ∀ r : Fin (k + 1),
        (fR ℓ r : TauCeti.CoordinateSpace d → ℂ) ζ =
          (((1 + ‖ζ‖ ^ 2) ^ ((-N - (-(s + N))) / 2) : ℝ) : ℂ) *
            fourierOpR (scaleX h (remSym ℓ r)) v ζ :=
      ae_all_iff.2 fun ℓ ↦ ae_all_iff.2 fun r ↦ hfR_ae ℓ r
    filter_upwards [sobolevLp_coeFn s _,
      Lp.coeFn_sub (∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val • fL ℓ)
        (∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0)),
      hL_sum, hR_sum, hL_ae_all, hR_ae_all] with ζ hsob hsub hLs hRs hLa hRa
    rw [hsob, hsub, Pi.sub_apply, hLs, hRs, halg ζ, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have hexpL : ((s - k) - (-k : ℝ)) / 2 = s / 2 := by ring
    have hexpR : (-N - (-(s + N))) / 2 = s / 2 := by ring
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hLa ℓ, hexpL]; ring
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hge : M ≤ ℓ.val + r.val
      · simp only [hge, ↓reduceIte, hRa ℓ r, hexpR]; ring
      · simp only [hge, ↓reduceIte, mul_zero]
  have hLp_eq : sobolevLp s (dilateSchwartz h hh.1
        (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χtilde x : ℂ)) u)) =
      (∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val • fL ℓ) -
        ∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0) :=
    Lp.ext hLHS_ae
  rw [norm_semiclassicalSobolevLp_eq_dilate h hh.1 s,
    norm_semiclassicalSobolevLp_eq_dilate h hh.1 (s - k),
    norm_semiclassicalSobolevLp_eq_dilate h hh.1 (-N), hLp_eq]
  have hL_bd : ‖∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val • fL ℓ‖ ≤
      C1 * ‖sobolevLp (s - k) vw‖ := by
    calc ‖∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val • fL ℓ‖
        ≤ ∑ ℓ : Fin M, ‖(h : ℂ) ^ ℓ.val • fL ℓ‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ : Fin M, CL ℓ * ‖sobolevLp (s - k) vw‖ :=
          Finset.sum_le_sum fun ℓ _ ↦ by
            rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.1.le]
            exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.1.le hh.2)).trans
              (hfL_norm ℓ)
      _ = C1 * ‖sobolevLp (s - k) vw‖ := by
          rw [← Finset.sum_mul]
  have hR_bd : ‖∑ ℓ : Fin M, ∑ r : Fin (k + 1),
        (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0)‖ ≤
      C2 * h ^ K * ‖sobolevLp (-N) v‖ := by
    calc ‖∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0)‖
        ≤ ∑ ℓ : Fin M, ∑ r : Fin (k + 1),
          ‖if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ ℓ : Fin M, ∑ r : Fin (k + 1), CR ℓ r * h ^ K * ‖sobolevLp (-N) v‖ :=
          Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun r _ ↦ by
            by_cases hge : M ≤ ℓ.val + r.val
            · simp only [hge, ↓reduceIte, norm_smul, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hh.1.le]
              have hpow : h ^ (ℓ.val + r.val) ≤ h ^ K :=
                pow_le_pow_of_le_one hh.1.le hh.2 (hM_K.trans hge)
              calc h ^ (ℓ.val + r.val) * ‖fR ℓ r‖
                  ≤ h ^ K * (CR ℓ r * ‖sobolevLp (-N) v‖) :=
                    mul_le_mul hpow (hfR_norm ℓ r) (norm_nonneg _) (pow_nonneg hh.1.le K)
                _ = CR ℓ r * h ^ K * ‖sobolevLp (-N) v‖ := by ring
            · simp only [hge, ↓reduceIte, norm_zero]
              exact mul_nonneg (mul_nonneg (hCR_nn ℓ r) (pow_nonneg hh.1.le K)) (norm_nonneg _)
      _ = C2 * h ^ K * ‖sobolevLp (-N) v‖ := by
          dsimp only [C2]; simp_rw [← Finset.sum_mul]
  calc ‖(∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val • fL ℓ) -
          ∑ ℓ : Fin M, ∑ r : Fin (k + 1),
            (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0)‖
      ≤ ‖∑ ℓ : Fin M, (h : ℂ) ^ ℓ.val • fL ℓ‖ +
          ‖∑ ℓ : Fin M, ∑ r : Fin (k + 1),
            (if M ≤ ℓ.val + r.val then (h : ℂ) ^ (ℓ.val + r.val) • fR ℓ r else 0)‖ :=
        norm_sub_le _ _
    _ ≤ C1 * ‖sobolevLp (s - k) vw‖ +
          C2 * h ^ K * ‖sobolevLp (-N) v‖ := add_le_add hL_bd hR_bd
    _ ≤ C * ‖sobolevLp (s - k) vw‖ +
          C * h ^ K * ‖sobolevLp (-N) v‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (pow_nonneg hh.1.le K))
            (norm_nonneg _))

/-- **Localized 3-Cutoff Semiclassical Elliptic Regularity Estimate**: given nested $C_b^\infty$
cutoffs $\tilde{\chi}, \hat{\chi}, \chi_{\mathrm{out}}$ with $0 \le \hat{\chi} \le 1$,
$\hat{\chi} = 1$ and $\chi_{\mathrm{out}} = 1$ on $\mathrm{tsupport}\, \tilde{\chi}$, and
principal symbol ellipticity $|p(x, \xi)| \ge c_0 (1 + \|\xi\|^2)^{k/2}$ on
$\mathrm{tsupport}\, \hat{\chi}$, for every $s, N \in \mathbb{R}$ and $K \in \mathbb{N}$ there
exists $C \ge 0$ such that for all $h \in (0, 1]$ and $u \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$,
$$
  \|\tilde{\chi} u\|_{H_h^s}
  \le C \|\hat{\chi} P_h (\chi_{\mathrm{out}} u)\|_{H_h^{s - k}}
    + C h^K \|\chi_{\mathrm{out}} u\|_{H_h^{-N}}.
$$ -/
theorem local_semiclassical_parametrix_estimate_localized {k : ℕ}
    (terms : List (SemiclassicalDiffTerm d)) (hk : ∀ t ∈ terms, t.hPow ≤ k)
    {χtilde χhat χouter : TauCeti.CoordinateSpace d → ℝ}
    (hχt : IsCbSmooth (fun x ↦ (χtilde x : ℂ)))
    (hχh : IsCbSmooth (fun x ↦ (χhat x : ℂ)))
    (hχo : IsCbSmooth (fun x ↦ (χouter x : ℂ)))
    (hχh_01 : ∀ x, 0 ≤ χhat x ∧ χhat x ≤ 1)
    (hχ_nest : ∀ x ∈ tsupport χtilde, χhat x = 1)
    (hχ_outer : ∀ x ∈ tsupport χtilde, χouter x = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hell : ∀ x ∈ tsupport χhat, ∀ ξ : TauCeti.CoordinateSpace d,
      c₀ * (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) ≤ ‖diffOpPrincipalSym terms (x, ξ)‖)
    (s N : ℝ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖semiclassicalSobolevLp h s
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χtilde x : ℂ)) u)‖ ≤
        C * ‖semiclassicalSobolevLp h (s - k)
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χhat x : ℂ))
            (diffOpApply terms h (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χouter x : ℂ)) u)))‖ +
          C * h ^ K * ‖semiclassicalSobolevLp h (-N)
            (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χouter x : ℂ)) u)‖ := by
  obtain ⟨C, hC_nn, hC⟩ := local_semiclassical_parametrix_estimate_cutoff terms hk hχt hχh
    hχh_01 hχ_nest hc₀ hell s N K
  refine ⟨C, hC_nn, fun h hh u ↦ ?_⟩
  have heq : SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χtilde x : ℂ))
      (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χouter x : ℂ)) u) =
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χtilde x : ℂ)) u := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hχt.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply hχo.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply hχt.hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    by_cases hx : x ∈ tsupport χtilde
    · rw [hχ_outer x hx, Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul, zero_mul]
  simpa only [heq] using hC h hh (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χouter x : ℂ)) u)

/-- **Local Semiclassical Elliptic Regularity Estimate** via exact finite $M$-step left parametrix:
if $P_h = \mathrm{diffOpApply}\,\mathrm{terms}\,h$ has order $\le k$ and its semiclassical
principal symbol $p(x, \xi)$ satisfies $|p(x, \xi)| \ge c_0 (1 + \|\xi\|^2)^{k/2}$ on
$\mathrm{tsupport}\, \hat{\chi}$ (where $0 \le \hat{\chi} \le 1$ and $\hat{\chi} = 1$ on
$\mathrm{tsupport}\, \tilde{\chi}$), then for every $s, N \in \mathbb{R}$ and $K \in \mathbb{N}$
there exists $C \ge 0$ such that for all $h \in (0, 1]$ and
$u \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$,
$$
  \|\tilde{\chi} u\|_{H_h^s} \le C \|P_h u\|_{H_h^{s - k}} + C h^K \|u\|_{H_h^{-N}}.
$$ -/
theorem local_semiclassical_parametrix_estimate {k : ℕ}
    (terms : List (SemiclassicalDiffTerm d)) (hk : ∀ t ∈ terms, t.hPow ≤ k)
    {χtilde χhat : TauCeti.CoordinateSpace d → ℝ}
    (hχt : IsCbSmooth (fun x ↦ (χtilde x : ℂ)))
    (hχh : IsCbSmooth (fun x ↦ (χhat x : ℂ)))
    (hχh_01 : ∀ x, 0 ≤ χhat x ∧ χhat x ≤ 1)
    (hχ_nest : ∀ x ∈ tsupport χtilde, χhat x = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hell : ∀ x ∈ tsupport χhat, ∀ ξ : TauCeti.CoordinateSpace d,
      c₀ * (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) ≤ ‖diffOpPrincipalSym terms (x, ξ)‖)
    (s N : ℝ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖semiclassicalSobolevLp h s
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χtilde x : ℂ)) u)‖ ≤
        C * ‖semiclassicalSobolevLp h (s - k) (diffOpApply terms h u)‖ +
          C * h ^ K * ‖semiclassicalSobolevLp h (-N) u‖ := by
  obtain ⟨C0, hC0_nn, hC0⟩ := local_semiclassical_parametrix_estimate_cutoff terms hk hχt hχh
    hχh_01 hχ_nest hc₀ hell s N K
  obtain ⟨Cm, _, hCm⟩ := exists_semiclassicalSobolevLp_mul_bound
    (fun x ↦ (χhat x : ℂ)) hχh (s - k)
  refine ⟨max (C0 * Cm) C0, le_max_of_le_right hC0_nn, fun h hh u ↦ ?_⟩
  have h1 := hC0 h hh u
  have h2 := hCm h hh.1 hh.2 (diffOpApply terms h u)
  have hmul : C0 * ‖semiclassicalSobolevLp h (s - k)
        (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χhat x : ℂ)) (diffOpApply terms h u))‖ ≤
      (C0 * Cm) * ‖semiclassicalSobolevLp h (s - k) (diffOpApply terms h u)‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hC0_nn
  calc ‖semiclassicalSobolevLp h s
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χtilde x : ℂ)) u)‖
      ≤ C0 * ‖semiclassicalSobolevLp h (s - k)
          (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χhat x : ℂ)) (diffOpApply terms h u))‖ +
        C0 * h ^ K * ‖semiclassicalSobolevLp h (-N) u‖ := h1
    _ ≤ (C0 * Cm) * ‖semiclassicalSobolevLp h (s - k) (diffOpApply terms h u)‖ +
        C0 * h ^ K * ‖semiclassicalSobolevLp h (-N) u‖ := add_le_add hmul le_rfl
    _ ≤ max (C0 * Cm) C0 * ‖semiclassicalSobolevLp h (s - k) (diffOpApply terms h u)‖ +
        max (C0 * Cm) C0 * h ^ K * ‖semiclassicalSobolevLp h (-N) u‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh.1.le K))
          (norm_nonneg _))

end FiniteParametrix

end SemiclassicalAnalysis

end Microlocal
