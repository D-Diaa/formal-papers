module

public import PaperLib.Dynamics.NilfactorGowers.KroneckerFactor
public import PaperLib.Dynamics.NilfactorGowers.Nilmanifold
public import TauCeti.Analysis.InnerProductSpace.L2.Product

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Non-Abelian $2$-Step Heisenberg Skew-Product Separation from the Kronecker Subspace

This module formalizes the spectral and Host–Kra–Gowers uniformity analysis of the $2$-step
Heisenberg skew-product transformation $S_\alpha(u, v) = (u + \alpha, v + u)$ on the two-torus
$(\mathbb{R}/p\mathbb{Z})^2$ (`AddCircle p × AddCircle p`) with Haar probability measure
`haarAddCircle.prod haarAddCircle`:

1. **Orthonormal $2$-torus Fourier characters and skew-product Koopman action**:
   `AddCircle.torusFourier`, `AddCircle.torusFourierBasis` (via `HilbertBasis.prod fourierBasis
   fourierBasis`), `AddCircle.torusFourierLp`, exact character composition
   `AddCircle.torusFourier_comp_heisenbergSkew`, and $L^2$ Koopman action
   `AddCircle.compMeasurePreservingₗᵢ_heisenbergSkew_torusFourierLp`.
2. **Ergodicity and exact eigenvector-span (Kronecker) subspace**:
   Parseval vertical-mode vanishing `AddCircle.inner_torusFourierLp_eq_zero_of_vertical_ne_zero`,
   ergodicity `AddCircle.ergodic_heisenbergSkew` when `addOrderOf α = 0`, horizontal eigenfunctions
   `AddCircle.isKoopmanEigenfunction_torusFourier_zero`, orthogonality of vertical modes to all
   $L^2$ eigenvectors `AddCircle.torusFourierLp_mem_eigenvectorSpan_orthogonal`, exact closed-span
   identification `AddCircle.eigenvectorSpan_closure_heisenbergSkew_eq`, strict properness
   `AddCircle.eigenvectorSpan_closure_heisenbergSkew_lt_top`, failure of discrete spectrum
   `AddCircle.not_hasDiscreteSpectrum_heisenbergSkew`, and failure of weak mixing
   `AddCircle.not_isWeaklyMixing_heisenbergSkew`.
3. **Host–Kra–Gowers $U^2$-versus-$U^3$ separation**:
   for the unit-modulus vertical coordinate observable `torusFourier 0 1`,
   `AddCircle.diagU2Seminorm_heisenbergSkew_vertical` (`= 0` for arbitrary `α`),
   `AddCircle.hostKraSeminorm_one_heisenbergSkew_vertical` (`= 0`),
   `AddCircle.hostKraSeminorm_two_heisenbergSkew_vertical` (`= 0`),
   `AddCircle.hostKraSeminorm_three_heisenbergSkew_vertical` (`= 1`), together with the concrete
   `[Nontrivial]` separation witness `AddCircle.exists_nontrivial_heisenbergSkew_separation` on
   `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)` at irrational angle `√2`.

## Main declarations

* `AddCircle.torusFourier`, `AddCircle.torusFourierBasis`, `AddCircle.torusFourierLp`,
  `AddCircle.torusFourier_comp_heisenbergSkew`,
  `AddCircle.compMeasurePreservingₗᵢ_heisenbergSkew_torusFourierLp`.
* `AddCircle.inner_torusFourierLp_eq_zero_of_vertical_ne_zero`,
  `AddCircle.ergodic_heisenbergSkew`, `AddCircle.isKoopmanEigenfunction_torusFourier_zero`,
  `AddCircle.torusFourierLp_mem_eigenvectorSpan_orthogonal`,
  `AddCircle.eigenvectorSpan_closure_heisenbergSkew_eq`,
  `AddCircle.eigenvectorSpan_closure_heisenbergSkew_lt_top`,
  `AddCircle.torusFourierLp_mem_kroneckerSubspace_orthogonal`,
  `AddCircle.kroneckerSubspace_heisenbergSkew_eq`,
  `AddCircle.kroneckerSubspace_heisenbergSkew_lt_top`,
  `AddCircle.not_hasDiscreteSpectrum_heisenbergSkew`,
  `AddCircle.not_isWeaklyMixing_heisenbergSkew`.
* `AddCircle.diagU2Seminorm_heisenbergSkew_vertical`,
  `AddCircle.hostKraSeminorm_one_heisenbergSkew_vertical`,
  `AddCircle.hostKraSeminorm_two_heisenbergSkew_vertical`,
  `AddCircle.hostKraSeminorm_three_heisenbergSkew_vertical`,
  `AddCircle.heisenbergSkew_separation`,
  `AddCircle.exists_nontrivial_heisenbergSkew_separation`.
-/

public section

open Filter Function Set Finset MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace Topology

namespace AddCircle

/-! ### 1. Orthonormal 2-torus Fourier characters and skew-product Koopman action -/

section ContinuousCharacters
variable {p : ℝ}

private lemma fourier_map_add (n : ℤ) (x y : AddCircle p) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

/-- The bundled continuous two-torus Fourier character
`χ_{m, k}(u, v) = fourier m u * fourier k v` on `AddCircle p × AddCircle p`. -/
noncomputable def torusFourier (m k : ℤ) : C(AddCircle p × AddCircle p, ℂ) where
  toFun q := fourier m q.1 * fourier k q.2
  continuous_toFun :=
    ((fourier m).continuous.comp continuous_fst).mul ((fourier k).continuous.comp continuous_snd)

/-- Definitional unfolding of the underlying map of `AddCircle.torusFourier`. -/
theorem torusFourier_def (m k : ℤ) :
    (torusFourier (p := p) m k : AddCircle p × AddCircle p → ℂ) =
      fun q ↦ fourier m q.1 * fourier k q.2 := by rfl

/-- Pointwise evaluation of `AddCircle.torusFourier`. -/
@[simp, grind =]
theorem torusFourier_apply (m k : ℤ) (q : AddCircle p × AddCircle p) :
    torusFourier m k q = fourier m q.1 * fourier k q.2 := by rfl

/-- Every two-torus Fourier character `torusFourier m k` has pointwise norm `1`. -/
theorem norm_torusFourier_apply (m k : ℤ) (q : AddCircle p × AddCircle p) :
    ‖torusFourier m k q‖ = 1 := by
  rw [torusFourier_apply, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe,
    mul_one]

/-- Pointwise unit modulus `‖torusFourier 0 1 q‖ = 1` of the vertical coordinate character. -/
theorem norm_torusFourier_zero_one :
    ∀ q : AddCircle p × AddCircle p, ‖torusFourier (p := p) 0 1 q‖ = 1 :=
  norm_torusFourier_apply 0 1

/-- **Skew-product Fourier character identity:**
`torusFourier m k (heisenbergSkew α q) = fourier m α * torusFourier (m + k) k q`. -/
theorem torusFourier_comp_heisenbergSkew (α : AddCircle p) (m k : ℤ)
    (q : AddCircle p × AddCircle p) :
    torusFourier m k (heisenbergSkew α q) = fourier m α * torusFourier (m + k) k q := by
  rw [heisenbergSkew_apply, torusFourier_apply, torusFourier_apply, fourier_map_add,
    fourier_map_add, fourier_add]
  ring

/-- **First dynamical multiplicative derivative of the vertical character `torusFourier 0 1`:**
for every lag `h : ℕ`, `Δ_{S_α, h} χ_{0, 1}(q) = fourier 1 (Nat.choose h 2 • α) * χ_{h, 0}(q)`. -/
theorem dynMulDeriv_heisenbergSkew_torusFourier_zero_one (α : AddCircle p) (h : ℕ)
    (q : AddCircle p × AddCircle p) :
    dynMulDeriv (heisenbergSkew α) h (torusFourier 0 1) q =
      fourier 1 (Nat.choose h 2 • α) * torusFourier h 0 q := by
  rcases q with ⟨u, v⟩
  rw [dynMulDeriv_apply, heisenbergSkew_iterate_apply, torusFourier_apply, torusFourier_apply,
    torusFourier_apply]
  dsimp only
  rw [fourier_zero, fourier_zero, fourier_zero, one_mul, one_mul, mul_one, fourier_map_add,
    fourier_map_add]
  have hconj : fourier 1 v * starRingEnd ℂ (fourier 1 v) = 1 := by
    rw [Complex.mul_conj', fourier_apply, Circle.norm_coe, Complex.ofReal_one, one_pow]
  have hhu : fourier 1 (h • u) = fourier (h : ℤ) u := by
    simp only [fourier_apply, one_zsmul, natCast_zsmul]
  rw [hhu]
  calc
    (fourier 1 v * fourier (h : ℤ) u * fourier 1 (Nat.choose h 2 • α)) *
        starRingEnd ℂ (fourier 1 v)
        = fourier 1 (Nat.choose h 2 • α) * fourier (h : ℤ) u *
            (fourier 1 v * starRingEnd ℂ (fourier 1 v)) := by ring
    _ = fourier 1 (Nat.choose h 2 • α) * fourier (h : ℤ) u := by rw [hconj, mul_one]

/-- **Second dynamical multiplicative derivative of `torusFourier 0 1`:**
for all lags `h, m : ℕ`, `Δ_{S_α, m} (Δ_{S_α, h} χ_{0, 1})(q) = fourier 1 ((m * h) • α)` is a
constant of modulus `1`. -/
theorem dynMulDeriv_dynMulDeriv_heisenbergSkew_torusFourier_zero_one (α : AddCircle p) (h m : ℕ)
    (q : AddCircle p × AddCircle p) :
    dynMulDeriv (heisenbergSkew α) m
      (dynMulDeriv (heisenbergSkew α) h (torusFourier 0 1)) q =
        fourier 1 ((m * h : ℕ) • α) := by
  rcases q with ⟨u, v⟩
  rw [dynMulDeriv_apply, dynMulDeriv_heisenbergSkew_torusFourier_zero_one,
    dynMulDeriv_heisenbergSkew_torusFourier_zero_one, heisenbergSkew_iterate_apply,
    torusFourier_apply, torusFourier_apply]
  dsimp only
  rw [fourier_zero, fourier_zero, mul_one, mul_one, fourier_map_add, map_mul]
  have h1 : fourier 1 (Nat.choose h 2 • α) * starRingEnd ℂ (fourier 1 (Nat.choose h 2 • α)) =
      1 := by
    rw [Complex.mul_conj', fourier_apply, Circle.norm_coe, Complex.ofReal_one, one_pow]
  have h2 : fourier (h : ℤ) u * starRingEnd ℂ (fourier (h : ℤ) u) = 1 := by
    rw [Complex.mul_conj', fourier_apply, Circle.norm_coe, Complex.ofReal_one, one_pow]
  have h3 : fourier (h : ℤ) (m • α) = fourier 1 ((m * h : ℕ) • α) := by
    simp only [fourier_apply, one_zsmul, ← natCast_zsmul, mul_comm m h, mul_zsmul, Nat.cast_mul]
  calc
    fourier 1 (Nat.choose h 2 • α) * (fourier (h : ℤ) u * fourier (h : ℤ) (m • α)) *
        (starRingEnd ℂ (fourier 1 (Nat.choose h 2 • α)) * starRingEnd ℂ (fourier (h : ℤ) u))
        = (fourier 1 (Nat.choose h 2 • α) * starRingEnd ℂ (fourier 1 (Nat.choose h 2 • α))) *
            (fourier (h : ℤ) u * starRingEnd ℂ (fourier (h : ℤ) u)) *
            fourier (h : ℤ) (m • α) := by ring
    _ = fourier 1 ((m * h : ℕ) • α) := by rw [h1, h2, h3]; ring

end ContinuousCharacters

section HaarBasisAndKoopman
variable {p : ℝ} [hp : Fact (0 < p)]

/-- Uniform-norm identity `‖torusFourier m k‖ = 1` in `C(AddCircle p × AddCircle p, ℂ)`. -/
theorem norm_torusFourier (m k : ℤ) : ‖torusFourier (p := p) m k‖ = 1 := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  simp_rw [norm_torusFourier_apply]
  exact ciSup_const

/-- Every character `torusFourier m k` belongs to `MemLp · ⊤ (haarAddCircle.prod haarAddCircle)`. -/
theorem memLp_top_torusFourier (m k : ℤ) :
    MemLp (torusFourier (p := p) m k) ⊤ (haarAddCircle.prod haarAddCircle) :=
  memLp_top_of_bound (torusFourier (p := p) m k).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun q ↦ (norm_torusFourier_apply m k q).le)

/-- `L^∞` membership of the vertical coordinate character `torusFourier 0 1`. -/
theorem memLp_top_torusFourier_zero_one :
    MemLp (torusFourier (p := p) 0 1) ⊤ (haarAddCircle.prod haarAddCircle) :=
  memLp_top_torusFourier 0 1

/-- Every character `torusFourier m k` belongs to `MemLp · q (haarAddCircle.prod haarAddCircle)` for
all `q : ℝ≥0∞`. -/
theorem memLp_torusFourier (m k : ℤ) (q : ℝ≥0∞) :
    MemLp (torusFourier (p := p) m k) q (haarAddCircle.prod haarAddCircle) :=
  (memLp_top_torusFourier m k).mono_exponent le_top

/-- The `(ℤ × ℤ)`-indexed orthonormal **two-torus Fourier Hilbert basis** of
`Lp ℂ 2 (haarAddCircle.prod haarAddCircle)`, constructed as `HilbertBasis.prod fourierBasis
fourierBasis`. -/
noncomputable def torusFourierBasis :
    HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp))) :=
  HilbertBasis.prod fourierBasis fourierBasis

/-- Definitional unfolding of `AddCircle.torusFourierBasis`. -/
theorem torusFourierBasis_def :
    torusFourierBasis (p := p) = HilbertBasis.prod fourierBasis fourierBasis := by rfl

/-- The `(m, k)`-th `L²` two-torus Fourier character `torusFourierBasis (m, k)` in
`Lp ℂ 2 (haarAddCircle.prod haarAddCircle)`. -/
noncomputable def torusFourierLp (m k : ℤ) :
    Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) :=
  torusFourierBasis (m, k)

/-- Definitional unfolding of `AddCircle.torusFourierLp`. -/
theorem torusFourierLp_def (m k : ℤ) :
    torusFourierLp (p := p) m k = torusFourierBasis (m, k) := by rfl

/-- Evaluation of `AddCircle.torusFourierBasis` at `(m, k)` returns `AddCircle.torusFourierLp`. -/
@[simp, grind =]
theorem torusFourierBasis_apply (m k : ℤ) :
    torusFourierBasis (p := p) (m, k) = torusFourierLp m k := by rfl

/-- Tensor-product factorization `torusFourierLp m k = Lp.prodMul (fourierLp 2 m) (fourierLp 2 k)`.
-/
theorem torusFourierLp_eq_prodMul (m k : ℤ) :
    torusFourierLp (p := p) m k = Lp.prodMul (fourierLp 2 m) (fourierLp 2 k) := by
  rw [torusFourierLp_def, torusFourierBasis_def, HilbertBasis.prod_apply, coe_fourierBasis]

/-- Almost-everywhere representative of `torusFourierLp m k` on `haarAddCircle.prod haarAddCircle`.
-/
theorem coeFn_torusFourierLp (m k : ℤ) :
    ⇑(torusFourierLp (p := p) m k) =ᵐ[haarAddCircle.prod haarAddCircle] torusFourier m k := by
  rw [torusFourierLp_eq_prodMul]
  filter_upwards [Lp.coeFn_prodMul (fourierLp (T := p) 2 m) (fourierLp (T := p) 2 k),
    Measure.quasiMeasurePreserving_fst.tendsto_ae (coeFn_fourierLp (T := p) 2 m),
    Measure.quasiMeasurePreserving_snd.tendsto_ae (coeFn_fourierLp (T := p) 2 k)] with q h1 h2 h3
  rw [h1, h2, h3, torusFourier_apply]

/-- Identification of `torusFourierLp m k` with `ContinuousMap.toLp` of `torusFourier m k`. -/
theorem torusFourierLp_eq_toLp (m k : ℤ) :
    torusFourierLp (p := p) m k =
      ContinuousMap.toLp 2 (haarAddCircle.prod haarAddCircle) ℂ (torusFourier m k) :=
  Lp.ext <| (coeFn_torusFourierLp m k).trans
    (ContinuousMap.coeFn_toLp (haarAddCircle.prod haarAddCircle) (torusFourier m k)).symm

/-- Orthonormality of `torusFourierBasis` in `Lp ℂ 2 (haarAddCircle.prod haarAddCircle)`. -/
theorem orthonormal_torusFourierBasis :
    Orthonormal ℂ (torusFourierBasis (p := p)) :=
  (torusFourierBasis (p := p)).orthonormal

private lemma integral_fourier_haarAddCircle (n : ℤ) :
    ∫ x : AddCircle p, fourier n x ∂haarAddCircle = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := p) n) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm] using h

/-- Haar integral of `torusFourier m k` over `AddCircle p × AddCircle p`. -/
theorem integral_torusFourier (m k : ℤ) :
    ∫ q, torusFourier (p := p) m k q ∂(haarAddCircle.prod haarAddCircle) =
      if m = 0 ∧ k = 0 then 1 else 0 := by
  rw [torusFourier_def, integral_prod_mul (fun u ↦ fourier m u) (fun v ↦ fourier k v),
    integral_fourier_haarAddCircle, integral_fourier_haarAddCircle]
  by_cases hm : m = 0 <;> by_cases hk : k = 0 <;> simp [hm, hk]

/-- **`L²` Koopman action of `heisenbergSkew α` on two-torus Fourier characters:**
`U_{S_α}(torusFourierLp m k) = fourier m α • torusFourierLp (m + k) k`. -/
theorem compMeasurePreservingₗᵢ_heisenbergSkew_torusFourierLp (α : AddCircle p) (m k : ℤ) :
    Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α) (measurePreserving_heisenbergSkew α)
      (torusFourierLp m k) = fourier m α • torusFourierLp (m + k) k := by
  rw [Lp.compMeasurePreservingₗᵢ_apply, torusFourierLp_eq_toLp, torusFourierLp_eq_toLp]
  let φ : C(AddCircle p × AddCircle p, AddCircle p × AddCircle p) :=
    ⟨heisenbergSkew α, (heisenbergSkew α).continuous⟩
  have hcomp : (torusFourier m k).comp φ = fourier m α • torusFourier (m + k) k := by
    ext q; exact torusFourier_comp_heisenbergSkew α m k q
  exact (Lp.compMeasurePreserving_toLp ℂ (torusFourier m k) φ
    (measurePreserving_heisenbergSkew α)).trans (hcomp ▸ map_smul _ _ _)

end HaarBasisAndKoopman

/-! ### 2. Ergodicity and exact eigenvector-span (Kronecker) subspace of `heisenbergSkew` -/

section ErgodicityAndKronecker
variable {p : ℝ} [hp : Fact (0 < p)]

private lemma fourier_ne_one_of_addOrderOf_eq_zero {α : AddCircle p} (hα : addOrderOf α = 0)
    {m : ℤ} (hm : m ≠ 0) : fourier m α ≠ 1 := by
  intro h1
  have h0 : m • α = 0 := AddCircle.injective_toCircle hp.out.ne' <| Subtype.ext <| by
    simpa only [fourier_apply] using h1.trans (@fourier_zero' p).symm
  exact (addOrderOf_eq_zero_iff.mp hα) (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨m, hm, h0⟩)

/-- **Parseval vertical-mode vanishing for `L²` Koopman eigenvectors of `heisenbergSkew α`.**
For any `α : AddCircle p` and any `g : Lp ℂ 2 (haarAddCircle.prod haarAddCircle)` satisfying
`U_{S_α} g = c • g`, every Fourier coefficient `⟪torusFourierLp m k, g⟫_ℂ` with nonzero vertical
frequency `k ≠ 0` vanishes. -/
theorem inner_torusFourierLp_eq_zero_of_vertical_ne_zero (α : AddCircle p)
    {g : Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp))} {c : ℂ}
    (hg : Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α) (measurePreserving_heisenbergSkew α) g =
      c • g) (m : ℤ) {k : ℤ} (hk : k ≠ 0) :
    ⟪torusFourierLp m k, g⟫_ℂ = 0 := by
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  have hc : ‖c‖ = 1 :=
    (measurePreserving_heisenbergSkew α).norm_eq_one_of_isKoopmanEigenfunction
      ((measurePreserving_heisenbergSkew α).isKoopmanEigenfunction_of_koopman_smul hg0 hg)
  have hstep (n : ℤ) : ‖⟪torusFourierLp (n - k) k, g⟫_ℂ‖ = ‖⟪torusFourierLp n k, g⟫_ℂ‖ := by
    have hiso := (Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α)
      (measurePreserving_heisenbergSkew α)).inner_map_map (torusFourierLp (n - k) k) g
    rw [compMeasurePreservingₗᵢ_heisenbergSkew_torusFourierLp, sub_add_cancel, hg,
      inner_smul_left, inner_smul_right] at hiso
    have hn : ‖⟪torusFourierLp n k, g⟫_ℂ‖ = ‖⟪torusFourierLp (n - k) k, g⟫_ℂ‖ := by
      simpa [norm_mul, fourier_apply, Circle.norm_coe, hc] using congrArg norm hiso
    exact hn.symm
  have hshift (r : ℕ) : ‖⟪torusFourierLp (m - (r : ℤ) * k) k, g⟫_ℂ‖ =
      ‖⟪torusFourierLp m k, g⟫_ℂ‖ := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.cast_succ, show m - ((r : ℤ) + 1) * k = (m - (r : ℤ) * k) - k by ring, hstep, ih]
  have hinj : Function.Injective (fun r : ℕ ↦ (m - (r : ℤ) * k, k)) := fun r₁ r₂ h ↦ by
    have h1 : m - (r₁ : ℤ) * k = m - (r₂ : ℤ) * k := congrArg Prod.fst h
    exact Nat.cast_injective (mul_right_cancel₀ hk (sub_eq_zero.mp (by linear_combination -h1)))
  have hsum : Summable (fun r : ℕ ↦ ‖⟪torusFourierBasis (m - (r : ℤ) * k, k), g⟫_ℂ‖ ^ 2) :=
    ((torusFourierBasis (p := p)).summable_norm_sq_inner g).comp_injective hinj
  simp_rw [torusFourierBasis_apply, hshift] at hsum
  have h0 : ‖⟪torusFourierLp m k, g⟫_ℂ‖ ^ 2 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- **Horizontal non-constant mode vanishing for `heisenbergSkew α`-invariant `L²` observables.**
When `addOrderOf α = 0` and `U_{S_α} g = g`, `⟪torusFourierLp m 0, g⟫_ℂ = 0` for all `m ≠ 0`. -/
theorem inner_torusFourierLp_zero_eq_zero_of_fixed {α : AddCircle p} (hα : addOrderOf α = 0)
    {g : Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp))}
    (hg : Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α) (measurePreserving_heisenbergSkew α) g =
      g) {m : ℤ} (hm : m ≠ 0) :
    ⟪torusFourierLp m 0, g⟫_ℂ = 0 := by
  have hg1 : Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α) (measurePreserving_heisenbergSkew α)
      g = (1 : ℂ) • g := by simpa using hg
  have hm0 := compMeasurePreservingₗᵢ_heisenbergSkew_torusFourierLp α m 0
  rw [add_zero] at hm0
  exact (measurePreserving_heisenbergSkew α).inner_eq_zero_of_koopman_smul_of_norm_eq_one
    hm0 hg1 (by simp [fourier_apply]) (fourier_ne_one_of_addOrderOf_eq_zero hα hm)

/-- Every `L²` vector fixed by `heisenbergSkew α` (`addOrderOf α = 0`) is a scalar multiple of the
constant character `torusFourierLp 0 0`. -/
theorem eq_smul_torusFourierLp_zero_zero_of_fixed {α : AddCircle p} (hα : addOrderOf α = 0)
    {g : Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp))}
    (hg : Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α) (measurePreserving_heisenbergSkew α) g =
      g) :
    g = ⟪torusFourierLp 0 0, g⟫_ℂ • torusFourierLp 0 0 := by
  have hg1 : Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α) (measurePreserving_heisenbergSkew α)
      g = (1 : ℂ) • g := by simpa using hg
  apply (torusFourierBasis (p := p)).repr.injective
  ext ⟨m, k⟩
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, torusFourierBasis_apply]
  by_cases hk : k = 0
  · subst hk
    by_cases hm : m = 0
    · subst hm
      have h11 : ⟪torusFourierLp (p := p) 0 0, torusFourierLp 0 0⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ← torusFourierBasis_apply,
          orthonormal_torusFourierBasis.1 (0, 0)]
        simp
      rw [h11, mul_one]
    · have h0 : ⟪torusFourierLp (p := p) m 0, torusFourierLp 0 0⟫_ℂ = 0 := by
        rw [← torusFourierBasis_apply, ← torusFourierBasis_apply]
        exact orthonormal_torusFourierBasis.2 (by simp [hm])
      rw [inner_torusFourierLp_zero_eq_zero_of_fixed hα hg hm, h0, mul_zero]
  · have h0 : ⟪torusFourierLp (p := p) m k, torusFourierLp 0 0⟫_ℂ = 0 := by
      rw [← torusFourierBasis_apply, ← torusFourierBasis_apply]
      exact orthonormal_torusFourierBasis.2 (by simp [hk])
    rw [inner_torusFourierLp_eq_zero_of_vertical_ne_zero α hg1 m hk, h0, mul_zero]

/-- **Ergodicity of the $2$-step Heisenberg skew-product.** When `α : AddCircle p` has infinite
additive order (`addOrderOf α = 0`), `heisenbergSkew α` is ergodic with respect to
`haarAddCircle.prod haarAddCircle`. -/
theorem ergodic_heisenbergSkew {α : AddCircle p} (hα : addOrderOf α = 0) :
    Ergodic (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) := by
  rw [(measurePreserving_heisenbergSkew α).ergodic_iff_fixedSpace_ae_eq_const]
  intro f hf
  rw [TauCeti.Probability.mem_fixedSpace_iff,
    TauCeti.Probability.compMeasurePreserving_eq_self_iff] at hf
  let g_fn : AddCircle p × AddCircle p → ℂ := fun q ↦ (f q : ℂ)
  have hg_lp : MemLp g_fn 2 (haarAddCircle.prod haarAddCircle) :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp f)
  let g : Lp ℂ 2 (haarAddCircle.prod haarAddCircle) := hg_lp.toLp g_fn
  have hg_fix : Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α)
      (measurePreserving_heisenbergSkew α) g = g := by
    rw [Lp.compMeasurePreservingₗᵢ_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving g (measurePreserving_heisenbergSkew α),
      (measurePreserving_heisenbergSkew α).quasiMeasurePreserving.ae_eq_comp hg_lp.coeFn_toLp,
      hg_lp.coeFn_toLp, hf] with q h1 h2 h3 hfq
    rw [h1, h2, h3]
    exact congrArg Complex.ofReal hfq
  have hgeq := eq_smul_torusFourierLp_zero_zero_of_fixed hα hg_fix
  let c : ℂ := ⟪torusFourierLp 0 0, g⟫_ℂ
  refine ⟨c.re, ?_⟩
  filter_upwards [hg_lp.coeFn_toLp, Lp.ext_iff.mp hgeq,
    Lp.coeFn_smul c (torusFourierLp (p := p) 0 0), coeFn_torusFourierLp (p := p) 0 0] with
    q h1 h2 h3 h4
  have hc_eq : (f q : ℂ) = c := by
    calc (f q : ℂ) = g q := h1.symm
      _ = (c • torusFourierLp 0 0) q := h2
      _ = c * torusFourier 0 0 q := by rw [h3, Pi.smul_apply, h4, smul_eq_mul]
      _ = c := by simp [torusFourier_apply]
  exact (congrArg Complex.re hc_eq).trans rfl

/-- **Horizontal characters are measurable Koopman eigenfunctions of `heisenbergSkew α`:**
for every `m : ℤ`, `torusFourier m 0` is a Koopman eigenfunction of `heisenbergSkew α` with
eigenvalue `fourier m α`. -/
theorem isKoopmanEigenfunction_torusFourier_zero (α : AddCircle p) (m : ℤ) :
    IsKoopmanEigenfunction (heisenbergSkew α)
      ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) (fourier m α) (torusFourier m 0) := by
  have hm0 : torusFourierLp (p := p) m 0 ≠ 0 := by
    intro h0
    have hn : ‖torusFourierLp (p := p) m 0‖ = 1 := by
      rw [← torusFourierBasis_apply]
      exact orthonormal_torusFourierBasis.1 (m, 0)
    simp [h0] at hn
  have hsmul := compMeasurePreservingₗᵢ_heisenbergSkew_torusFourierLp (p := p) α m 0
  rw [add_zero] at hsmul
  exact ((measurePreserving_heisenbergSkew α).isKoopmanEigenfunction_of_koopman_smul hm0
    hsmul).congr_ae (measurePreserving_heisenbergSkew α).quasiMeasurePreserving
    (coeFn_torusFourierLp m 0)

/-- **Orthogonality of vertical Fourier modes to the Kronecker subspace:**
every vertical-frequency character `torusFourierLp m k` with `k ≠ 0` belongs to the orthogonal
complement of the closed `ℂ`-linear span of `L²` Koopman eigenvectors of `heisenbergSkew α`. -/
theorem torusFourierLp_mem_eigenvectorSpan_orthogonal (α : AddCircle p) (m : ℤ) {k : ℤ}
    (hk : k ≠ 0) :
    torusFourierLp m k ∈
      (Submodule.span ℂ {v : Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) |
        ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α)
          (measurePreserving_heisenbergSkew α) v = c • v}).topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro v hv
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
  rintro g ⟨c, hg⟩
  rw [← inner_conj_symm, inner_torusFourierLp_eq_zero_of_vertical_ne_zero α hg m hk, map_zero]

/-- **Exact closed-span eigenvector (Kronecker) subspace of `heisenbergSkew α`:**
the topological closure of the `ℂ`-linear span of all `L²` eigenvectors of `heisenbergSkew α`
equals the closed `ℂ`-linear span of the horizontal characters `{torusFourierLp m 0 | m : ℤ}`. -/
theorem eigenvectorSpan_closure_heisenbergSkew_eq (α : AddCircle p) :
    (Submodule.span ℂ {v : Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) |
      ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α)
        (measurePreserving_heisenbergSkew α) v = c • v}).topologicalClosure =
      (Submodule.span ℂ
        (Set.range fun m : ℤ ↦ torusFourierLp (p := p) m 0)).topologicalClosure := by
  let K0 := Submodule.span ℂ {v : Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) |
    ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α)
      (measurePreserving_heisenbergSkew α) v = c • v}
  let H0 := Submodule.span ℂ (Set.range fun m : ℤ ↦ torusFourierLp (p := p) m 0)
  have hHK : H0.topologicalClosure ≤ K0.topologicalClosure :=
    Submodule.topologicalClosure_mono <| Submodule.span_mono <| by
      rintro _ ⟨m, rfl⟩
      refine ⟨fourier m α, ?_⟩
      simpa using compMeasurePreservingₗᵢ_heisenbergSkew_torusFourierLp (p := p) α m 0
  refine le_antisymm ?_ hHK
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.orthogonal_orthogonal_eq_closure]
  refine Submodule.orthogonal_le fun g hg ↦ ?_
  have hterm : ∀ ij : ℤ × ℤ,
      ((torusFourierBasis (p := p)).repr g ij • torusFourierBasis ij) ∈ K0ᗮ := by
    rintro ⟨m, k⟩
    rw [HilbertBasis.repr_apply_apply, torusFourierBasis_apply]
    by_cases hk : k = 0
    · subst hk
      have h0 : ⟪torusFourierLp (p := p) m 0, g⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal H0 g).mp hg _ (Submodule.subset_span ⟨m, rfl⟩)
      rw [h0, zero_smul]
      exact K0ᗮ.zero_mem
    · refine K0ᗮ.smul_mem _ ?_
      rw [← Submodule.orthogonal_closure]
      exact torusFourierLp_mem_eigenvectorSpan_orthogonal α m hk
  have hcl : (g : Lp ℂ 2 (haarAddCircle.prod haarAddCircle)) ∈ closure (K0ᗮ : Set _) :=
    mem_closure_of_tendsto ((torusFourierBasis (p := p)).hasSum_repr g)
      (Eventually.of_forall fun s ↦ K0ᗮ.sum_mem fun ij _ ↦ hterm ij)
  rwa [(Submodule.isClosed_orthogonal K0).closure_eq] at hcl

/-- **Strict properness of the Kronecker subspace of `heisenbergSkew α`:**
the closed span of `L²` eigenvectors of `heisenbergSkew α` is strictly smaller than `⊤` (witnessed
by `torusFourierLp 0 1`). -/
theorem eigenvectorSpan_closure_heisenbergSkew_lt_top (α : AddCircle p) :
    (Submodule.span ℂ {v : Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) |
      ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α)
        (measurePreserving_heisenbergSkew α) v = c • v}).topologicalClosure < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem := torusFourierLp_mem_eigenvectorSpan_orthogonal (p := p) α 0 one_ne_zero
  rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  have hn : ‖torusFourierLp (p := p) 0 1‖ = 1 := by
    rw [← torusFourierBasis_apply]
    exact orthonormal_torusFourierBasis.1 (0, 1)
  simp [hmem] at hn

/-- **Vertical Fourier modes lie in `(kroneckerSubspace (heisenbergSkew α) ... )ᗮ`:**
every vertical-frequency character `torusFourierLp m k` with `k ≠ 0` belongs to the orthogonal
complement of `MeasureTheory.kroneckerSubspace` for `heisenbergSkew α`. -/
theorem torusFourierLp_mem_kroneckerSubspace_orthogonal (α : AddCircle p) (m : ℤ) {k : ℤ}
    (hk : k ≠ 0) :
    torusFourierLp m k ∈
      (kroneckerSubspace (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
        (measurePreserving_heisenbergSkew α))ᗮ := by
  rw [kroneckerSubspace_def]
  exact torusFourierLp_mem_eigenvectorSpan_orthogonal α m hk

/-- **Exact `MeasureTheory.kroneckerSubspace` of `heisenbergSkew α`:**
`kroneckerSubspace` of `heisenbergSkew α` equals the closed `ℂ`-linear span of the horizontal
Fourier characters `{torusFourierLp m 0 | m : ℤ}`. -/
theorem kroneckerSubspace_heisenbergSkew_eq (α : AddCircle p) :
    kroneckerSubspace (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
      (measurePreserving_heisenbergSkew α) =
      (Submodule.span ℂ
        (Set.range fun m : ℤ ↦ torusFourierLp (p := p) m 0)).topologicalClosure := by
  rw [kroneckerSubspace_def]
  exact eigenvectorSpan_closure_heisenbergSkew_eq α

/-- **Strict properness of `MeasureTheory.kroneckerSubspace` of `heisenbergSkew α`.** -/
theorem kroneckerSubspace_heisenbergSkew_lt_top (α : AddCircle p) :
    kroneckerSubspace (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
      (measurePreserving_heisenbergSkew α) < ⊤ := by
  rw [kroneckerSubspace_def]
  exact eigenvectorSpan_closure_heisenbergSkew_lt_top α

/-- **Failure of discrete spectrum:** `heisenbergSkew α` never has discrete spectrum on
`haarAddCircle.prod haarAddCircle`. -/
theorem not_hasDiscreteSpectrum_heisenbergSkew (α : AddCircle p) :
    ¬ HasDiscreteSpectrum (heisenbergSkew α)
      ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) := by
  rw [hasDiscreteSpectrum_iff_of_isFiniteMeasure]
  rintro ⟨hmp, htop⟩
  have heq : hmp = measurePreserving_heisenbergSkew α := Subsingleton.elim _ _
  subst heq
  exact (eigenvectorSpan_closure_heisenbergSkew_lt_top α).ne htop

/-- **Failure of weak mixing:** when `addOrderOf α = 0`, `heisenbergSkew α` is not weakly mixing on
`haarAddCircle.prod haarAddCircle` (witnessed by the non-constant horizontal eigenfunction
`torusFourier 1 0` with eigenvalue `fourier 1 α ≠ 1`). -/
theorem not_isWeaklyMixing_heisenbergSkew {α : AddCircle p} (hα : addOrderOf α = 0) :
    ¬ IsWeaklyMixing (heisenbergSkew α)
      ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) := by
  intro hwm
  have heig := isKoopmanEigenfunction_torusFourier_zero (p := p) α 1
  have hc1 := (hwm.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction heig).1
  exact fourier_ne_one_of_addOrderOf_eq_zero hα one_ne_zero hc1

end ErgodicityAndKronecker

/-! ### 3. Vanishing $U^1, U^2$ versus unit $U^3$ Host–Kra–Gowers seminorm -/

section UniformitySeparation
variable {p : ℝ} [hp : Fact (0 < p)]

/-- **Vanishing diagonal-square $U^2$ seminorm of the vertical character `torusFourier 0 1`:**
holds for arbitrary rotation parameter `α : AddCircle p`. -/
theorem diagU2Seminorm_heisenbergSkew_vertical (α : AddCircle p) :
    diagU2Seminorm (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
      (measurePreserving_heisenbergSkew α) (torusFourier 0 1) = 0 := by
  have hint0 (h : ℕ) (hh : 1 ≤ h) :
      ∫ q, dynMulDeriv (heisenbergSkew α) h (torusFourier (p := p) 0 1) q
        ∂(haarAddCircle.prod haarAddCircle) = 0 := by
    simp_rw [dynMulDeriv_heisenbergSkew_torusFourier_zero_one]
    rw [integral_const_mul, integral_torusFourier]
    have hh0 : h ≠ 0 := by omega
    simp [hh0]
  have hlim0 : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹ * ∑ h ∈ range H,
      ‖∫ q, dynMulDeriv (heisenbergSkew α) h (torusFourier (p := p) 0 1) q
        ∂(haarAddCircle.prod haarAddCircle)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun H ↦ mul_nonneg (inv_nonneg.mpr
      (Nat.cast_nonneg H)) (sum_nonneg fun _ _ ↦ sq_nonneg _))
      (eventually_atTop.mpr ⟨1, fun H hH ↦ ?_⟩)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    dsimp only [Function.comp_apply]
    rw [← sum_range_add_sum_Ico _ hH, sum_range_one]
    have htail : ∑ h ∈ Ico 1 H,
        ‖∫ q, dynMulDeriv (heisenbergSkew α) h (torusFourier (p := p) 0 1) q
          ∂(haarAddCircle.prod haarAddCircle)‖ ^ 2 = 0 :=
      sum_eq_zero fun h hh ↦ by rw [hint0 h (mem_Ico.mp hh).1, norm_zero, sq, mul_zero]
    have h0 : ‖∫ q, dynMulDeriv (heisenbergSkew α) 0 (torusFourier (p := p) 0 1) q
        ∂(haarAddCircle.prod haarAddCircle)‖ ^ 2 = 1 := by
      simp_rw [dynMulDeriv_zero, norm_torusFourier_zero_one, Complex.ofReal_one, one_pow]
      rw [integral_const, probReal_univ, one_smul, norm_one, one_pow]
    rw [htail, add_zero, h0, mul_one]
  have hp4 : diagU2Seminorm (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
      (measurePreserving_heisenbergSkew α) (torusFourier 0 1) ^ 4 = 0 :=
    tendsto_nhds_unique
      (tendsto_cesaro_norm_sq_integral_dynMulDeriv (measurePreserving_heisenbergSkew α)
        memLp_top_torusFourier_zero_one) hlim0
  exact (pow_eq_zero_iff (by omega : 4 ≠ 0)).mp hp4

/-- **Vanishing degree-$1$ Host–Kra–Gowers seminorm of the vertical character `torusFourier 0 1`.**
-/
theorem hostKraSeminorm_one_heisenbergSkew_vertical {α : AddCircle p} (hα : addOrderOf α = 0) :
    hostKraSeminorm (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
      (measurePreserving_heisenbergSkew α) 1 (torusFourier 0 1) = 0 := by
  rw [hostKraSeminorm_one_eq_norm_integral (measurePreserving_heisenbergSkew α)
    (ergodic_heisenbergSkew hα) (memLp_torusFourier 0 1 2), integral_torusFourier]
  simp

/-- **Vanishing degree-$2$ Host–Kra–Gowers seminorm of the vertical character `torusFourier 0 1`.**
-/
theorem hostKraSeminorm_two_heisenbergSkew_vertical {α : AddCircle p} (hα : addOrderOf α = 0) :
    hostKraSeminorm (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
      (measurePreserving_heisenbergSkew α) 2 (torusFourier 0 1) = 0 := by
  rw [hostKraSeminorm_two_eq_diagU2Seminorm (measurePreserving_heisenbergSkew α)
    (ergodic_heisenbergSkew hα) memLp_top_torusFourier_zero_one,
    diagU2Seminorm_heisenbergSkew_vertical]

/-- **Unit degree-$3$ Host–Kra–Gowers seminorm of the vertical character `torusFourier 0 1`:**
when `addOrderOf α = 0`, `‖torusFourier 0 1‖_{U^3(S_α, μ)} = 1`. -/
theorem hostKraSeminorm_three_heisenbergSkew_vertical {α : AddCircle p} (hα : addOrderOf α = 0) :
    hostKraSeminorm (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
      (measurePreserving_heisenbergSkew α) 3 (torusFourier 0 1) = 1 := by
  let μ := (@haarAddCircle p hp).prod (@haarAddCircle p hp)
  let hS := measurePreserving_heisenbergSkew α
  have herg := ergodic_heisenbergSkew hα
  have hpow1 (h m : ℕ) :
      hostKraPower (heisenbergSkew α) μ hS 1
        (dynMulDeriv (heisenbergSkew α) m
          (dynMulDeriv (heisenbergSkew α) h (torusFourier 0 1))) = 1 := by
    have hf_top := (memLp_top_torusFourier_zero_one.dynMulDeriv hS h).dynMulDeriv hS m
    have h1 := hostKraSeminorm_one_eq_norm_integral hS herg (hf_top.mono_exponent le_top)
    have hint : ∫ q, dynMulDeriv (heisenbergSkew α) m
        (dynMulDeriv (heisenbergSkew α) h (torusFourier 0 1)) q ∂μ =
          fourier 1 ((m * h : ℕ) • α) := by
      simp_rw [dynMulDeriv_dynMulDeriv_heisenbergSkew_torusFourier_zero_one]
      rw [integral_const, probReal_univ, one_smul]
    rw [hint, fourier_apply, Circle.norm_coe] at h1
    have hnn := hostKraPower_nonneg hS le_rfl hf_top
    have hr : hostKraSeminorm (heisenbergSkew α) μ hS 1
        (dynMulDeriv (heisenbergSkew α) m
          (dynMulDeriv (heisenbergSkew α) h (torusFourier 0 1))) ^ (2 : ℕ) = 1 ^ (2 : ℕ) :=
      congrArg (· ^ (2 : ℕ)) h1
    rwa [hostKraSeminorm_def, pow_one, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
      show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one, one_pow] at hr
  have hlim1 : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ _m ∈ range M, (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨1, fun M hM ↦ by
      dsimp only
      rw [sum_const, card_range, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]⟩
  have hpow2 (h : ℕ) :
      hostKraPower (heisenbergSkew α) μ hS 2
        (dynMulDeriv (heisenbergSkew α) h (torusFourier 0 1)) = 1 := by
    rw [hostKraPower_succ_succ]
    simp_rw [hpow1 h]
    exact hlim1.limsup_eq
  have hpow3 : hostKraPower (heisenbergSkew α) μ hS 3 (torusFourier 0 1) = 1 := by
    rw [hostKraPower_succ_succ]
    simp_rw [hpow2]
    exact hlim1.limsup_eq
  rw [hostKraSeminorm_def, hpow3, Real.one_rpow]

/-- **Combined $2$-step Heisenberg skew-product Kronecker and $U^2$-vs-$U^3$ separation theorem:**
for `α : AddCircle p` with `addOrderOf α = 0`, `heisenbergSkew α` is ergodic, fails both discrete
spectrum and weak mixing, has Kronecker subspace equal to the closed horizontal-character span, and
its unit-modulus vertical observable `torusFourier 0 1` satisfies `U^1 = U^2 = 0` and `U^3 = 1`. -/
theorem heisenbergSkew_separation {α : AddCircle p} (hα : addOrderOf α = 0) :
    Ergodic (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) ∧
      (∀ m : ℤ, IsKoopmanEigenfunction (heisenbergSkew α)
        ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) (fourier m α) (torusFourier m 0)) ∧
      (∀ m k : ℤ, k ≠ 0 → torusFourierLp m k ∈
        (Submodule.span ℂ {v : Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) |
          ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α)
            (measurePreserving_heisenbergSkew α) v = c • v}).topologicalClosureᗮ) ∧
      (Submodule.span ℂ {v : Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) |
        ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α)
          (measurePreserving_heisenbergSkew α) v = c • v}).topologicalClosure =
        (Submodule.span ℂ (Set.range fun m : ℤ ↦ torusFourierLp (p := p) m 0)).topologicalClosure ∧
      (Submodule.span ℂ {v : Lp ℂ 2 ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) |
        ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ (heisenbergSkew α)
          (measurePreserving_heisenbergSkew α) v = c • v}).topologicalClosure < ⊤ ∧
      ¬ HasDiscreteSpectrum (heisenbergSkew α)
        ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) ∧
      ¬ IsWeaklyMixing (heisenbergSkew α)
        ((@haarAddCircle p hp).prod (@haarAddCircle p hp)) ∧
      (∀ q : AddCircle p × AddCircle p, ‖torusFourier (p := p) 0 1 q‖ = 1) ∧
      hostKraSeminorm (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
        (measurePreserving_heisenbergSkew α) 1 (torusFourier 0 1) = 0 ∧
      hostKraSeminorm (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
        (measurePreserving_heisenbergSkew α) 2 (torusFourier 0 1) = 0 ∧
      hostKraSeminorm (heisenbergSkew α) ((@haarAddCircle p hp).prod (@haarAddCircle p hp))
        (measurePreserving_heisenbergSkew α) 3 (torusFourier 0 1) = 1 :=
  ⟨ergodic_heisenbergSkew hα,
    isKoopmanEigenfunction_torusFourier_zero α,
    fun m _ hk ↦ torusFourierLp_mem_eigenvectorSpan_orthogonal α m hk,
    eigenvectorSpan_closure_heisenbergSkew_eq α,
    eigenvectorSpan_closure_heisenbergSkew_lt_top α,
    not_hasDiscreteSpectrum_heisenbergSkew α,
    not_isWeaklyMixing_heisenbergSkew hα,
    norm_torusFourier_zero_one,
    hostKraSeminorm_one_heisenbergSkew_vertical hα,
    hostKraSeminorm_two_heisenbergSkew_vertical hα,
    hostKraSeminorm_three_heisenbergSkew_vertical hα⟩

end UniformitySeparation

/-! ### 4. Concrete `[Nontrivial]` separation witness on `(ℝ / ℤ)²` at irrational angle `√2` -/

section Witness

/-- **Concrete `[Nontrivial]` witness on `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`:**
there exist an angle `α : AddCircle (1 : ℝ)` (`α = ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))`), the
Haar probability measure `μ` on `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`, a measure-preservation
witness `hS`, and the unit-modulus vertical observable `f = torusFourier 0 1` such that
`addOrderOf α = 0`, `heisenbergSkew α` is ergodic, fails both discrete spectrum and weak mixing, and
`hostKraSeminorm ... 1 f = 0`, `hostKraSeminorm ... 2 f = 0`, `hostKraSeminorm ... 3 f = 1`. -/
theorem exists_nontrivial_heisenbergSkew_separation :
    ∃ (α : AddCircle (1 : ℝ)) (μ : Measure (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
      (hS : MeasurePreserving (heisenbergSkew α) μ μ)
      (f : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℂ),
      Nontrivial (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ∧
        α = ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) ∧
        addOrderOf α = 0 ∧
        IsProbabilityMeasure μ ∧
        Ergodic (heisenbergSkew α) μ ∧
        ¬ HasDiscreteSpectrum (heisenbergSkew α) μ ∧
        ¬ IsWeaklyMixing (heisenbergSkew α) μ ∧
        MemLp f ⊤ μ ∧
        (∀ q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ‖f q‖ = 1) ∧
        hostKraSeminorm (heisenbergSkew α) μ hS 1 f = 0 ∧
        hostKraSeminorm (heisenbergSkew α) μ hS 2 f = 0 ∧
        hostKraSeminorm (heisenbergSkew α) μ hS 3 f = 1 := by
  have hp1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let α : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  have hα : addOrderOf α = 0 := by
    rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
    intro q hq
    rw [div_one] at hq
    exact irrational_sqrt_two ⟨q, hq⟩
  have hne : (0 : AddCircle (1 : ℝ)) ≠ α := fun h0 ↦ by
    simpa [hα] using congrArg addOrderOf h0
  have hnt : Nontrivial (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    ⟨(0, 0), (α, 0), fun h ↦ hne (congrArg Prod.fst h)⟩
  exact ⟨α, haarAddCircle.prod haarAddCircle, measurePreserving_heisenbergSkew α,
    torusFourier (p := 1) 0 1, hnt, rfl, hα, inferInstance, ergodic_heisenbergSkew hα,
    not_hasDiscreteSpectrum_heisenbergSkew α, not_isWeaklyMixing_heisenbergSkew hα,
    memLp_top_torusFourier_zero_one, norm_torusFourier_zero_one,
    hostKraSeminorm_one_heisenbergSkew_vertical hα,
    hostKraSeminorm_two_heisenbergSkew_vertical hα,
    hostKraSeminorm_three_heisenbergSkew_vertical hα⟩

end Witness

end AddCircle
