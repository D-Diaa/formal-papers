module

public import PaperLib.NumericalAnalysis.Multigrid.Circulant.SpectralCirculant

/-!
# Circulant Downsampling, Dyadic Symbol Folding, and Petrov–Galerkin Coarsening

Harmonic and matrix-analytic theory of dyadic coarsening for spectral circulant operators generated
by continuous periodic symbols in `C(AddCircle (2 * Real.pi), ℂ)`:

1. **Trigonometric polynomial predicate and minimal trigonometric degree**:
   `PaperLib.AddCircle.IsTrigPoly` (ring, scalar, and star closure) and
   `PaperLib.AddCircle.trigPolyDegree` (attainment via `Nat.sInf_mem`,
   `trigPolyDegree f ≤ d ↔ f ∈ trigPolySubmodule d`, and degree bounds under multiplication,
   addition, and conjugation).
2. **Dyadic symbol-folding operator**: `PaperLib.AddCircle.dyadicFold`
   (`ψ(g)(θ) = (g(θ/2) + g(θ/2 + π)) / 2` lifted continuously to `AddCircle (2 * Real.pi)`), dyadic
   grid-node evaluation, preservation of real and nonnegative real values, mode folding
   (`ψ(e_{2k}) = e_k`, `ψ(e_{2k+1}) = 0`), Fourier coefficient decimation `â_k(ψ(g)) = â_{2k}(g)`,
   and degree halving `deg(ψ(g)) ≤ deg(g) / 2`.
3. **Iterated Galerkin degree recurrences**: uniform and eventual upper bounds
   `PaperLib.AddCircle.galerkin_degree_le_max`,
   `PaperLib.AddCircle.eventually_galerkin_degree_le_max`, and
   `PaperLib.AddCircle.eventually_galerkin_degree_le` for coarse-grid stencil degree sequences
   satisfying `z_{ℓ + 1} ≤ (z_ℓ + 2 * q) / 2`.
4. **Even-index downsampling, circulant prolongation, and Petrov–Galerkin coarse identity**:
   `PaperLib.Matrix.evenDownsample`, `PaperLib.Matrix.circulantProlongation`, unitary DFT
   intertwining `PaperLib.Matrix.evenDownsample_mul_conjTranspose_posDFTMatrix` and dual
   Fourier-space prolongation block structure
   `PaperLib.Matrix.posDFTMatrix_mul_circulantProlongation_mul_conjTranspose`, the Petrov–Galerkin
   coarse circulant identity `PaperLib.Matrix.petrovGalerkin_spectralCirculant`, full column rank,
   Hermitian positive definiteness of the coarse Gram matrix, and a concrete `Fin 4 → Fin 2` linear
   prolongation / discrete Laplacian stencil witness.

## Main definitions
- `PaperLib.AddCircle.IsTrigPoly`, `PaperLib.AddCircle.trigPolyDegree`,
  `PaperLib.AddCircle.dyadicFold`.
- `PaperLib.Matrix.evenDownsample`, `PaperLib.Matrix.circulantProlongation`.

## Main results
- `PaperLib.AddCircle.mem_trigPolySubmodule_trigPolyDegree`,
  `PaperLib.AddCircle.trigPolyDegree_le_iff`, `PaperLib.AddCircle.trigPolyDegree_add_le`,
  `PaperLib.AddCircle.trigPolyDegree_mul_le`, `PaperLib.AddCircle.trigPolyDegree_star`.
- `PaperLib.AddCircle.dyadicFold_coe`, `PaperLib.AddCircle.dyadicFold_apply_fourierGridNode`,
  `PaperLib.AddCircle.im_dyadicFold_eq_zero`, `PaperLib.AddCircle.re_dyadicFold_nonneg`,
  `PaperLib.AddCircle.dyadicFold_fourier_even`, `PaperLib.AddCircle.dyadicFold_fourier_odd`,
  `PaperLib.AddCircle.dyadicFold_mem_trigPolySubmodule`,
  `PaperLib.AddCircle.trigPolyDegree_dyadicFold_le`, `PaperLib.AddCircle.fourierCoeff_dyadicFold`.
- `PaperLib.AddCircle.galerkin_degree_le_max`,
  `PaperLib.AddCircle.eventually_galerkin_degree_le_max`,
  `PaperLib.AddCircle.eventually_galerkin_degree_le`.
- `PaperLib.Matrix.evenDownsample_mul_conjTranspose_posDFTMatrix`,
  `PaperLib.Matrix.posDFTMatrix_mul_circulantProlongation_mul_conjTranspose`,
  `PaperLib.Matrix.evenDownsample_mul_spectralCirculant_mul_transpose`,
  `PaperLib.Matrix.petrovGalerkin_spectralCirculant`,
  `PaperLib.Matrix.conjTranspose_circulantProlongation_mul_self`,
  `PaperLib.Matrix.posDef_conjTranspose_circulantProlongation_mul_self`,
  `PaperLib.Matrix.injective_mulVec_circulantProlongation`,
  `PaperLib.Matrix.exists_petrovGalerkin_linearProlongation_fin2`.

## References
- Anne Greenbaum, *Iterative Methods for Solving Linear Systems*, Frontiers in Applied Mathematics
  17, SIAM, 1997, DOI: 10.1137/1.9781611970937.
- Yousef Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed.,
  SIAM, 2003, DOI: 10.1137/1.9780898718003.
- Stefano Serra-Capizzano and Cristina Tablino-Possio, *Multigrid Methods for Multilevel Circulant
  Matrices*, SIAM J. Sci. Comput., 2004, DOI: 10.1137/s1064827501388509.
-/

public section

open scoped BigOperators Matrix ComplexOrder

namespace PaperLib

local instance instFactTwoPiPosCoarseFolding : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

namespace AddCircle

open _root_.AddCircle

/-! ### 1. Minimal trigonometric degree -/

/-- A continuous symbol `f ∈ C(AddCircle (2 * Real.pi), ℂ)` is a trigonometric polynomial if it
belongs to `trigPolySubmodule d` for some finite degree bound `d : ℕ`. -/
def IsTrigPoly (f : C(AddCircle (2 * Real.pi), ℂ)) : Prop :=
  ∃ d : ℕ, f ∈ trigPolySubmodule d

theorem isTrigPoly_def (f : C(AddCircle (2 * Real.pi), ℂ)) :
    IsTrigPoly f = (∃ d : ℕ, f ∈ trigPolySubmodule d) := by rfl

@[grind =] theorem isTrigPoly_iff (f : C(AddCircle (2 * Real.pi), ℂ)) :
    IsTrigPoly f ↔ ∃ d : ℕ, f ∈ trigPolySubmodule d := by rfl

/-- The zero symbol is a trigonometric polynomial. -/
theorem IsTrigPoly.zero : IsTrigPoly 0 := ⟨0, Submodule.zero_mem _⟩

/-- The unit constant symbol `1` is a trigonometric polynomial. -/
theorem IsTrigPoly.one : IsTrigPoly 1 := ⟨0, one_mem_trigPolySubmodule 0⟩

/-- Every constant continuous symbol is a trigonometric polynomial. -/
theorem IsTrigPoly.const (c : ℂ) :
    IsTrigPoly (ContinuousMap.const (AddCircle (2 * Real.pi)) c) :=
  ⟨0, const_mem_trigPolySubmodule 0 c⟩

/-- Every exponential mode `fourier k` (`k : ℤ`) is a trigonometric polynomial. -/
theorem IsTrigPoly.fourier (k : ℤ) : IsTrigPoly (fourier (T := 2 * Real.pi) k) :=
  ⟨k.natAbs, fourier_mem_trigPolySubmodule (by rw [Int.natCast_natAbs])⟩

/-- Trigonometric polynomials are closed under addition. -/
theorem IsTrigPoly.add {f g : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hg : IsTrigPoly g) : IsTrigPoly (f + g) := by
  rcases hf with ⟨d₁, hf₁⟩; rcases hg with ⟨d₂, hg₂⟩
  exact ⟨max d₁ d₂, Submodule.add_mem _ (trigPolySubmodule_mono (le_max_left _ _) hf₁)
    (trigPolySubmodule_mono (le_max_right _ _) hg₂)⟩

/-- Trigonometric polynomials are closed under negation. -/
theorem IsTrigPoly.neg {f : C(AddCircle (2 * Real.pi), ℂ)} (hf : IsTrigPoly f) :
    IsTrigPoly (-f) := by rcases hf with ⟨d, hf⟩; exact ⟨d, Submodule.neg_mem _ hf⟩

/-- Trigonometric polynomials are closed under subtraction. -/
theorem IsTrigPoly.sub {f g : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hg : IsTrigPoly g) : IsTrigPoly (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Trigonometric polynomials are closed under complex scalar multiplication. -/
theorem IsTrigPoly.smul (c : ℂ) {f : C(AddCircle (2 * Real.pi), ℂ)} (hf : IsTrigPoly f) :
    IsTrigPoly (c • f) := by rcases hf with ⟨d, hf⟩; exact ⟨d, Submodule.smul_mem _ c hf⟩

/-- Trigonometric polynomials are closed under pointwise multiplication. -/
theorem IsTrigPoly.mul {f g : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hg : IsTrigPoly g) : IsTrigPoly (f * g) := by
  rcases hf with ⟨d₁, hf₁⟩; rcases hg with ⟨d₂, hg₂⟩
  exact ⟨d₁ + d₂, mul_mem_trigPolySubmodule hf₁ hg₂⟩

/-- Trigonometric polynomials are closed under pointwise complex conjugation (`star`). -/
theorem IsTrigPoly.star {f : C(AddCircle (2 * Real.pi), ℂ)} (hf : IsTrigPoly f) :
    IsTrigPoly (star f) := by rcases hf with ⟨d, hf⟩; exact ⟨d, star_mem_trigPolySubmodule hf⟩

/-- The minimal trigonometric degree `inf {d : ℕ | f ∈ trigPolySubmodule d}` of a continuous
periodic symbol `f` (taking value `0` when `f` is not a trigonometric polynomial). -/
noncomputable def trigPolyDegree (f : C(AddCircle (2 * Real.pi), ℂ)) : ℕ :=
  sInf {d : ℕ | f ∈ trigPolySubmodule d}

theorem trigPolyDegree_def (f : C(AddCircle (2 * Real.pi), ℂ)) :
    trigPolyDegree f = sInf {d : ℕ | f ∈ trigPolySubmodule d} := by rfl

/-- Every trigonometric polynomial belongs to `trigPolySubmodule` at its minimal degree. -/
theorem mem_trigPolySubmodule_trigPolyDegree {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) : f ∈ trigPolySubmodule (trigPolyDegree f) := by
  rcases hf with ⟨d, hd⟩; exact Nat.sInf_mem (s := {k : ℕ | f ∈ trigPolySubmodule k}) ⟨d, hd⟩

/-- For a trigonometric polynomial `f`, `trigPolyDegree f ≤ d` iff `f ∈ trigPolySubmodule d`. -/
theorem trigPolyDegree_le_iff {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (d : ℕ) :
    trigPolyDegree f ≤ d ↔ f ∈ trigPolySubmodule d :=
  ⟨fun hle ↦ trigPolySubmodule_mono hle (mem_trigPolySubmodule_trigPolyDegree hf),
    fun hd ↦ Nat.sInf_le (s := {k : ℕ | f ∈ trigPolySubmodule k}) hd⟩

@[simp, grind =] theorem trigPolyDegree_zero : trigPolyDegree 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    Nat.sInf_le (s := {d : ℕ | (0 : C(AddCircle (2 * Real.pi), ℂ)) ∈ trigPolySubmodule d})
      (Submodule.zero_mem (trigPolySubmodule 0))

/-- Every constant continuous symbol has minimal trigonometric degree `0`. -/
theorem trigPolyDegree_const (c : ℂ) :
    trigPolyDegree (ContinuousMap.const (AddCircle (2 * Real.pi)) c) = 0 :=
  Nat.eq_zero_of_le_zero <|
    Nat.sInf_le (s := {d : ℕ | ContinuousMap.const _ c ∈ trigPolySubmodule d})
      (const_mem_trigPolySubmodule 0 c)

/-- Minimal trigonometric degree of a sum is at most the maximum of the summand degrees. -/
theorem trigPolyDegree_add_le {f g : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hg : IsTrigPoly g) :
    trigPolyDegree (f + g) ≤ max (trigPolyDegree f) (trigPolyDegree g) :=
  Nat.sInf_le (s := {d : ℕ | f + g ∈ trigPolySubmodule d}) (Submodule.add_mem _
    (trigPolySubmodule_mono (le_max_left _ _) (mem_trigPolySubmodule_trigPolyDegree hf))
    (trigPolySubmodule_mono (le_max_right _ _) (mem_trigPolySubmodule_trigPolyDegree hg)))

/-- Minimal trigonometric degree is subadditive under pointwise multiplication. -/
theorem trigPolyDegree_mul_le {f g : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : IsTrigPoly f) (hg : IsTrigPoly g) :
    trigPolyDegree (f * g) ≤ trigPolyDegree f + trigPolyDegree g :=
  Nat.sInf_le (s := {d : ℕ | f * g ∈ trigPolySubmodule d}) (mul_mem_trigPolySubmodule
    (mem_trigPolySubmodule_trigPolyDegree hf) (mem_trigPolySubmodule_trigPolyDegree hg))

/-- Pointwise complex conjugation (`star`) preserves `trigPolyDegree`. -/
@[simp] theorem trigPolyDegree_star (f : C(AddCircle (2 * Real.pi), ℂ)) :
    trigPolyDegree (star f) = trigPolyDegree f := by
  rw [trigPolyDegree_def, trigPolyDegree_def]; congr 1; ext d
  exact ⟨fun h ↦ by have hss := star_mem_trigPolySubmodule h; rwa [star_star] at hss,
    star_mem_trigPolySubmodule⟩

/-! ### 2. Dyadic symbol-folding operator -/

private noncomputable def dyadicFoldRaw (g : C(AddCircle (2 * Real.pi), ℂ)) (θ : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * (g ((θ / 2 : ℝ) : AddCircle (2 * Real.pi)) +
    g ((θ / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)))

private lemma periodic_dyadicFoldRaw (g : C(AddCircle (2 * Real.pi), ℂ)) :
    Function.Periodic (dyadicFoldRaw g) (2 * Real.pi) := by
  intro θ
  simp only [dyadicFoldRaw, show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring,
    show θ / 2 + Real.pi + Real.pi = θ / 2 + 2 * Real.pi by ring,
    coe_add_period (2 * Real.pi) (θ / 2)]; ring

private noncomputable def dyadicFoldMap (g : C(AddCircle (2 * Real.pi), ℂ)) :
    C(AddCircle (2 * Real.pi), ℂ) where
  toFun := (periodic_dyadicFoldRaw g).lift
  continuous_toFun := continuous_coinduced_dom.mpr <| by
    change Continuous (dyadicFoldRaw g); unfold dyadicFoldRaw
    have : Continuous (fun x : ℝ ↦ (x : AddCircle (2 * Real.pi))) := continuous_quotient_mk'
    fun_prop

/-- The `ℂ`-linear dyadic symbol-folding operator `ψ : C(AddCircle (2 * Real.pi), ℂ) →ₗ[ℂ]
C(AddCircle (2 * Real.pi), ℂ)` sending `g` at `θ + 2πℤ` to `(g(θ/2) + g(θ/2 + π)) / 2`. -/
noncomputable def dyadicFold :
    C(AddCircle (2 * Real.pi), ℂ) →ₗ[ℂ] C(AddCircle (2 * Real.pi), ℂ) where
  toFun := dyadicFoldMap
  map_add' f g := by
    ext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
    change dyadicFoldRaw (f + g) θ = dyadicFoldRaw f θ + dyadicFoldRaw g θ
    simp only [dyadicFoldRaw, ContinuousMap.add_apply]; ring
  map_smul' c g := by
    ext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
    change dyadicFoldRaw (c • g) θ = c * dyadicFoldRaw g θ
    simp only [dyadicFoldRaw, ContinuousMap.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem dyadicFold_coe (g : C(AddCircle (2 * Real.pi), ℂ)) (θ : ℝ) :
    dyadicFold g (θ : AddCircle (2 * Real.pi)) =
      (2 : ℂ)⁻¹ * (g ((θ / 2 : ℝ) : AddCircle (2 * Real.pi)) +
        g ((θ / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi))) :=
  (periodic_dyadicFoldRaw g).lift_coe θ

/-- `dyadicFold` is contractive (`‖dyadicFold g‖ ≤ ‖g‖`) in the uniform norm. -/
theorem norm_dyadicFold_le (g : C(AddCircle (2 * Real.pi), ℂ)) :
    ‖dyadicFold g‖ ≤ ‖g‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦ ?_
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [dyadicFold_coe, norm_mul, show ‖(2 : ℂ)⁻¹‖ = (2⁻¹ : ℝ) by norm_num]
  have h1 := g.norm_coe_le_norm ((θ / 2 : ℝ) : AddCircle (2 * Real.pi))
  have h2 := g.norm_coe_le_norm ((θ / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi))
  have htri := norm_add_le (g ((θ / 2 : ℝ) : AddCircle (2 * Real.pi)))
    (g ((θ / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi)))
  linarith

/-- Evaluation of `dyadicFold g` at a coarse Fourier grid node `fourierGridNode m ℓ` averages `g`
over the fine harmonic alias pair `ℓ` and `ℓ + m` on `Fin (2 * m)`. -/
theorem dyadicFold_apply_fourierGridNode (m : ℕ) (g : C(AddCircle (2 * Real.pi), ℂ))
    (ℓ : Fin m) :
    dyadicFold g (fourierGridNode m ℓ) =
      (2 : ℂ)⁻¹ * (g (fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩) +
        g (fourierGridNode (2 * m) ⟨ℓ.val + m, by omega⟩)) := by
  rw [fourierGridNode_def, dyadicFold_coe, fourierGridNode_two_mul_add,
    fourierGridNode_two_mul_cast, ← QuotientAddGroup.mk_add]
  have hhalf : (2 * Real.pi * (ℓ : ℝ) / (m : ℝ)) / 2 = Real.pi * (ℓ : ℝ) / (m : ℝ) := by ring
  rw [hhalf]

/-- `dyadicFold` preserves real-valued periodic symbols (`Im = 0`). -/
theorem im_dyadicFold_eq_zero {g : C(AddCircle (2 * Real.pi), ℂ)}
    (hg : ∀ x, (g x).im = 0) (x : AddCircle (2 * Real.pi)) :
    (dyadicFold g x).im = 0 := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [dyadicFold_coe, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.add_im, hg, hg, add_zero, mul_zero]

/-- `dyadicFold` preserves pointwise nonnegativity of real parts (`0 ≤ Re`). -/
theorem re_dyadicFold_nonneg {g : C(AddCircle (2 * Real.pi), ℂ)}
    (hg : ∀ x, 0 ≤ (g x).re) (x : AddCircle (2 * Real.pi)) :
    0 ≤ (dyadicFold g x).re := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [dyadicFold_coe, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  have h1 := hg ((θ / 2 : ℝ) : AddCircle (2 * Real.pi))
  have h2 := hg ((θ / 2 + Real.pi : ℝ) : AddCircle (2 * Real.pi))
  linarith

/-- `dyadicFold` maps every even exponential mode `fourier (2 * k)` to `fourier k`. -/
@[simp]
theorem dyadicFold_fourier_even (k : ℤ) :
    dyadicFold (fourier (T := 2 * Real.pi) (2 * k)) = fourier (T := 2 * Real.pi) k := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  ext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [dyadicFold_coe, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ↑(2 * k) * ↑(θ / 2) / ↑(2 * Real.pi) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ) / ↑(2 * Real.pi) := by
    push_cast; field_simp [h2pi]
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ↑(2 * k) * ↑(θ / 2 + Real.pi) / ↑(2 * Real.pi) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ) / ↑(2 * Real.pi) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [h2pi]
  rw [h1, h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; ring

/-- `dyadicFold` annihilates every odd exponential mode `fourier (2 * k + 1)`. -/
@[simp]
theorem dyadicFold_fourier_odd (k : ℤ) :
    dyadicFold (fourier (T := 2 * Real.pi) (2 * k + 1)) = 0 := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  ext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [dyadicFold_coe, ContinuousMap.zero_apply, fourier_coe_apply, fourier_coe_apply]
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ↑(2 * k + 1) * ↑(θ / 2 + Real.pi) / ↑(2 * Real.pi) =
      (2 * (Real.pi : ℂ) * Complex.I * ↑(2 * k + 1) * ↑(θ / 2) / ↑(2 * Real.pi) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) + (Real.pi : ℂ) * Complex.I := by
    push_cast; field_simp [h2pi]; ring
  rw [h2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I, mul_one, mul_neg_one, add_neg_cancel, mul_zero]

/-- `dyadicFold` maps `trigPolySubmodule d` into `trigPolySubmodule (d / 2)`. -/
theorem dyadicFold_mem_trigPolySubmodule {d : ℕ} {g : C(AddCircle (2 * Real.pi), ℂ)}
    (hg : g ∈ trigPolySubmodule d) :
    dyadicFold g ∈ trigPolySubmodule (d / 2) := by
  rw [trigPolySubmodule_def] at hg
  induction hg using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨m, hm, rfl⟩; rw [Set.mem_Icc] at hm
    have hpar : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by omega
    rcases hpar with hpar | hpar
    · rw [hpar, dyadicFold_fourier_even]
      exact fourier_mem_trigPolySubmodule (abs_le.mpr ⟨by omega, by omega⟩)
    · rw [hpar, dyadicFold_fourier_odd]; exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- `dyadicFold` preserves trigonometric polynomials. -/
theorem IsTrigPoly.dyadicFold {g : C(AddCircle (2 * Real.pi), ℂ)} (hg : IsTrigPoly g) :
    IsTrigPoly (AddCircle.dyadicFold g) := by
  rcases hg with ⟨d, hg⟩; exact ⟨d / 2, dyadicFold_mem_trigPolySubmodule hg⟩

/-- `dyadicFold` halves the minimal trigonometric degree:
`trigPolyDegree (dyadicFold g) ≤ trigPolyDegree g / 2`. -/
theorem trigPolyDegree_dyadicFold_le {g : C(AddCircle (2 * Real.pi), ℂ)} (hg : IsTrigPoly g) :
    trigPolyDegree (dyadicFold g) ≤ trigPolyDegree g / 2 :=
  Nat.sInf_le (s := {d : ℕ | dyadicFold g ∈ trigPolySubmodule d})
    (dyadicFold_mem_trigPolySubmodule (mem_trigPolySubmodule_trigPolyDegree hg))

private noncomputable def fourierCoeffCLM (n : ℤ) :
    C(AddCircle (2 * Real.pi), ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ) n
      map_add' := fun f g ↦ by
        simp only [← fourierCoeff_toLp, map_add, ← fourierBasis_repr]; rfl
      map_smul' := fun c f ↦ by
        simp only [← fourierCoeff_toLp, map_smul, ← fourierBasis_repr, RingHom.id_apply]; rfl }
    ‖(ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := 2 * Real.pi)) ℂ)‖
    fun f ↦ by
      change ‖fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ) n‖ ≤ _
      rw [← fourierCoeff_toLp, ← fourierBasis_repr]
      calc ‖fourierBasis.repr (ContinuousMap.toLp 2 haarAddCircle ℂ f) n‖
          ≤ ‖fourierBasis.repr (ContinuousMap.toLp 2 haarAddCircle ℂ f)‖ :=
            lp.norm_apply_le_norm (by norm_num) _ n
        _ = ‖ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f‖ := fourierBasis.repr.norm_map _
        _ ≤ ‖ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := 2 * Real.pi)) ℂ‖ * ‖f‖ :=
            (ContinuousMap.toLp 2 haarAddCircle ℂ).le_opNorm f

/-- Fourier coefficient decimation under `dyadicFold`: for every `g ∈ C(AddCircle (2 * Real.pi), ℂ)`
and `k : ℤ`, `fourierCoeff (dyadicFold g) k = fourierCoeff g (2 * k)`. -/
theorem fourierCoeff_dyadicFold (g : C(AddCircle (2 * Real.pi), ℂ)) (k : ℤ) :
    fourierCoeff (dyadicFold g : AddCircle (2 * Real.pi) → ℂ) k =
      fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) (2 * k) := by
  let dyadicCLM : C(AddCircle (2 * Real.pi), ℂ) →L[ℂ] C(AddCircle (2 * Real.pi), ℂ) :=
    dyadicFold.mkContinuous 1 fun h ↦ by simpa using norm_dyadicFold_le h
  let L₁ : C(AddCircle (2 * Real.pi), ℂ) →L[ℂ] ℂ := (fourierCoeffCLM k).comp dyadicCLM
  let L₂ : C(AddCircle (2 * Real.pi), ℂ) →L[ℂ] ℂ := fourierCoeffCLM (2 * k)
  suffices hL : L₁ = L₂ from DFunLike.congr_fun hL g
  have hspan : Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi))) ≤
      LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    change fourierCoeff (dyadicFold (fourier m) : AddCircle (2 * Real.pi) → ℂ) k =
      fourierCoeff (fourier m : AddCircle (2 * Real.pi) → ℂ) (2 * k)
    have hpar : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by omega
    rcases hpar with hpar | hpar
    · rw [hpar, dyadicFold_fourier_even, fourierCoeff_fourier, fourierCoeff_fourier]
      simp only [Pi.single_apply]
      split_ifs <;> first | rfl | omega
    · rw [hpar, dyadicFold_fourier_odd, fourierCoeff_fourier]
      have h0 : fourierCoeff (((0 : C(AddCircle (2 * Real.pi), ℂ)) :
          AddCircle (2 * Real.pi) → ℂ)) k = 0 := by
        rw [← fourierCoeff_toLp, map_zero, ← fourierBasis_repr, map_zero]; rfl
      rw [h0, Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega]
  have hclosed : IsClosed (LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap :
      Set C(AddCircle (2 * Real.pi), ℂ)) := isClosed_eq L₁.continuous L₂.continuous
  have htop : (⊤ : Submodule ℂ C(AddCircle (2 * Real.pi), ℂ)) ≤
      LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap := by
    rw [← span_fourier_closure_eq_top]
    exact Submodule.topologicalClosure_minimal _ hspan hclosed
  ext h
  exact htop Submodule.mem_top

/-! ### 3. Iterated Galerkin degree recurrences -/

/-- Uniform degree bound for the coarse Galerkin recurrence `z (ℓ + 1) ≤ (z ℓ + 2 * q) / 2`: every
iterate satisfies `z ℓ ≤ max (z 0) (2 * q)`. -/
theorem galerkin_degree_le_max {z : ℕ → ℕ} {q : ℕ}
    (hstep : ∀ ℓ, z (ℓ + 1) ≤ (z ℓ + 2 * q) / 2) (ℓ : ℕ) :
    z ℓ ≤ max (z 0) (2 * q) := by
  induction ℓ with
  | zero => exact le_max_left _ _
  | succ ℓ ih => have := hstep ℓ; omega

/-- Eventual degree bound for a perturbed Galerkin recurrence: if
`z (ℓ + 1) ≤ max ((z ℓ + 2 * q) / 2) B` for all `ℓ ≥ ℓ₁`, then `z ℓ ≤ max (2 * q) B` for all
sufficiently large `ℓ ≥ ℓ₁`. -/
theorem eventually_galerkin_degree_le_max {z : ℕ → ℕ} {q B ℓ₁ : ℕ}
    (hstep : ∀ ℓ ≥ ℓ₁, z (ℓ + 1) ≤ max ((z ℓ + 2 * q) / 2) B) :
    ∃ ℓ₂ ≥ ℓ₁, ∀ ℓ ≥ ℓ₂, z ℓ ≤ max (2 * q) B := by
  have hdecay (t : ℕ) : z (ℓ₁ + t) ≤ max (z ℓ₁ - t) (max (2 * q) B) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := hstep (ℓ₁ + t) (by omega)
      rw [show ℓ₁ + (t + 1) = ℓ₁ + t + 1 by omega]
      omega
  refine ⟨ℓ₁ + z ℓ₁, by omega, fun ℓ hℓ ↦ ?_⟩
  have h := hdecay (ℓ - ℓ₁)
  rw [show ℓ₁ + (ℓ - ℓ₁) = ℓ by omega, show z ℓ₁ - (ℓ - ℓ₁) = 0 by omega,
    Nat.zero_max] at h
  exact h

/-- Eventual degree stabilization for the Galerkin recurrence `z (ℓ + 1) ≤ (z ℓ + 2 * q) / 2`:
there exists `ℓ₀` such that `z ℓ ≤ 2 * q` for all `ℓ ≥ ℓ₀`. -/
theorem eventually_galerkin_degree_le {z : ℕ → ℕ} {q : ℕ}
    (hstep : ∀ ℓ, z (ℓ + 1) ≤ (z ℓ + 2 * q) / 2) :
    ∃ ℓ₀, ∀ ℓ ≥ ℓ₀, z ℓ ≤ 2 * q := by
  obtain ⟨ℓ₀, _, hℓ₀⟩ := eventually_galerkin_degree_le_max (B := 0) (ℓ₁ := 0) fun ℓ _ ↦ by
    simpa using hstep ℓ
  exact ⟨ℓ₀, fun ℓ hℓ ↦ by simpa using hℓ₀ ℓ hℓ⟩

end AddCircle

namespace Matrix

open _root_.Matrix

/-! ### 4. Even-index downsampling, circulant prolongation, and Petrov–Galerkin coarsening -/

/-- The `m × (2 * m)` even-index downsampling matrix `K_{2m}` with `1` at `(r, 2 * r)` and `0`
elsewhere. -/
def evenDownsample (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℂ :=
  Matrix.of fun r s ↦ if s.val = 2 * r.val then 1 else 0

theorem evenDownsample_def (m : ℕ) :
    evenDownsample m = Matrix.of fun r s ↦ if s.val = 2 * r.val then 1 else 0 := by rfl

@[simp, grind =] theorem evenDownsample_apply (m : ℕ) (r : Fin m) (s : Fin (2 * m)) :
    evenDownsample m r s = if s.val = 2 * r.val then 1 else 0 := by rfl

/-- `evenDownsample m` has `{0, 1}` entries, so its conjugate transpose equals its transpose. -/
theorem conjTranspose_evenDownsample (m : ℕ) :
    (evenDownsample m)ᴴ = (evenDownsample m)ᵀ := by
  ext s r; simp only [conjTranspose_apply, transpose_apply, evenDownsample_apply]
  split_ifs <;> simp

/-- The `(2 * m) × m` circulant prolongation matrix `P_m(p) = spectralCirculant (2 * m) p * K_{2m}ᵀ`
associated with a continuous transfer symbol `p`. -/
noncomputable def circulantProlongation (m : ℕ) (p : C(AddCircle (2 * Real.pi), ℂ)) :
    Matrix (Fin (2 * m)) (Fin m) ℂ :=
  spectralCirculant (2 * m) p * (evenDownsample m)ᵀ

theorem circulantProlongation_def (m : ℕ) (p : C(AddCircle (2 * Real.pi), ℂ)) :
    circulantProlongation m p = spectralCirculant (2 * m) p * (evenDownsample m)ᵀ := by rfl

/-- The conjugate transpose of `circulantProlongation m p` is the circulant restriction operator
`evenDownsample m * (spectralCirculant (2 * m) p)ᴴ`. -/
theorem conjTranspose_circulantProlongation (m : ℕ) (p : C(AddCircle (2 * Real.pi), ℂ)) :
    (circulantProlongation m p)ᴴ = evenDownsample m * (spectralCirculant (2 * m) p)ᴴ := by
  rw [circulantProlongation_def, conjTranspose_mul, ← conjTranspose_evenDownsample,
    conjTranspose_conjTranspose]

private lemma conjTranspose_posDFTMatrix_apply (N : ℕ) (a b : Fin N) :
    (posDFTMatrix N)ᴴ a b = ((Real.sqrt N : ℂ)⁻¹) *
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (N : ℂ)) := by
  rw [conjTranspose_apply, posDFTMatrix_apply, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]; ring

/-- Discrete Fourier intertwining of even-index downsampling:
`(evenDownsample m * (posDFTMatrix (2 * m))ᴴ) r j = (√2)⁻¹ * (posDFTMatrix m)ᴴ r (j mod m)`. -/
theorem evenDownsample_mul_conjTranspose_posDFTMatrix (m : ℕ) [NeZero m]
    (r : Fin m) (j : Fin (2 * m)) :
    (evenDownsample m * (posDFTMatrix (2 * m))ᴴ) r j =
      ((Real.sqrt 2 : ℂ))⁻¹ * (posDFTMatrix m)ᴴ r ⟨j.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * r.val, by omega⟩]
  · simp only [evenDownsample_apply, ↓reduceIte, one_mul, conjTranspose_posDFTMatrix_apply]
    have hsqrt : ((Real.sqrt ↑(2 * m) : ℂ))⁻¹ =
        ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt (m : ℝ) : ℂ))⁻¹ := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul zero_le_two, Complex.ofReal_mul, mul_inv]
    set q : ℕ := j.val / m; set rem : ℕ := j.val % m
    have hexp : -2 * (Real.pi : ℂ) * Complex.I * ((2 * r.val : ℕ) : ℂ) * (j.val : ℂ) /
        ((2 * m : ℕ) : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (r.val : ℂ) * (rem : ℂ) / (m : ℂ) +
          (-((r.val : ℤ) * (q : ℤ)) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hdiv : (j.val : ℂ) = (m : ℂ) * (q : ℂ) + (rem : ℂ) := by
        exact_mod_cast (Nat.div_add_mod j.val m).symm
      conv_lhs => rw [hdiv]
      push_cast; field_simp [hm]; ring
    rw [hsqrt, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_assoc]
  · intro s _ hs; simp [evenDownsample_apply, show s.val ≠ 2 * r.val from fun h ↦ hs (Fin.ext h)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma posDFTMatrix_mul_transpose_evenDownsample_apply (m : ℕ) [NeZero m]
    (j : Fin (2 * m)) (r : Fin m) :
    (posDFTMatrix (2 * m) * (evenDownsample m)ᵀ) j r =
      ((Real.sqrt 2 : ℂ))⁻¹ * posDFTMatrix m ⟨j.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ r := by
  have hconj : posDFTMatrix (2 * m) * (evenDownsample m)ᵀ =
      (evenDownsample m * (posDFTMatrix (2 * m))ᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_evenDownsample]
  rw [hconj, conjTranspose_apply, evenDownsample_mul_conjTranspose_posDFTMatrix,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← RCLike.star_def,
    ← conjTranspose_apply, conjTranspose_conjTranspose]

/-- Dual Fourier-space block-column representation of `circulantProlongation m p`: row `j` and
column `ℓ` equals `(√2)⁻¹ * p(θ_{j, 2m})` when `j mod m = ℓ`, and `0` otherwise. -/
theorem posDFTMatrix_mul_circulantProlongation_mul_conjTranspose (m : ℕ) [NeZero m]
    (p : C(AddCircle (2 * Real.pi), ℂ)) (j : Fin (2 * m)) (ℓ : Fin m) :
    (posDFTMatrix (2 * m) * circulantProlongation m p * (posDFTMatrix m)ᴴ) j ℓ =
      if j.val % m = ℓ.val then
        ((Real.sqrt 2 : ℂ))⁻¹ * p (AddCircle.fourierGridNode (2 * m) j)
      else 0 := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  have hleft : posDFTMatrix (2 * m) * circulantProlongation m p =
      diagonal (fun i : Fin (2 * m) ↦ p (AddCircle.fourierGridNode (2 * m) i)) *
        (posDFTMatrix (2 * m) * (evenDownsample m)ᵀ) := by
    rw [circulantProlongation_def, spectralCirculant_def]
    have hassoc : posDFTMatrix (2 * m) *
        ((posDFTMatrix (2 * m))ᴴ *
          diagonal (fun i : Fin (2 * m) ↦ p (AddCircle.fourierGridNode (2 * m) i)) *
          posDFTMatrix (2 * m) * (evenDownsample m)ᵀ) =
        (posDFTMatrix (2 * m) * (posDFTMatrix (2 * m))ᴴ) *
          diagonal (fun i : Fin (2 * m) ↦ p (AddCircle.fourierGridNode (2 * m) i)) *
          (posDFTMatrix (2 * m) * (evenDownsample m)ᵀ) := by simp only [Matrix.mul_assoc]
    rw [hassoc, posDFTMatrix_mul_conjTranspose_self, Matrix.one_mul]
  rw [hleft, Matrix.mul_assoc, diagonal_mul]
  have hsum : ((posDFTMatrix (2 * m) * (evenDownsample m)ᵀ) * (posDFTMatrix m)ᴴ) j ℓ =
      ((Real.sqrt 2 : ℂ))⁻¹ *
        (posDFTMatrix m * (posDFTMatrix m)ᴴ) ⟨j.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ ℓ := by
    rw [Matrix.mul_apply]; simp only [posDFTMatrix_mul_transpose_evenDownsample_apply, mul_assoc]
    rw [← Finset.mul_sum, ← Matrix.mul_apply]
  rw [hsum, posDFTMatrix_mul_conjTranspose_self, Matrix.one_apply]
  by_cases hmod : j.val % m = ℓ.val
  · rw [show (⟨j.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ℓ from Fin.ext hmod]
    simp only [hmod, ↓reduceIte, mul_one]; ring
  · simp [hmod, show (⟨j.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) ≠ ℓ from
      fun h ↦ hmod (congrArg Fin.val h)]

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (F : Fin (2 * m) → α) :
    ∑ j : Fin (2 * m), F j =
      ∑ ℓ : Fin m, (F ⟨ℓ.val, by omega⟩ + F ⟨ℓ.val + m, by omega⟩) := by
  have heq : 2 * m = m + m := Nat.two_mul m
  calc ∑ j : Fin (2 * m), F j
      = ∑ j : Fin (m + m), F (finCongr heq.symm j) := (Equiv.sum_comp (finCongr heq.symm) F).symm
    _ = (∑ ℓ : Fin m, F (finCongr heq.symm (Fin.castAdd m ℓ))) +
          ∑ ℓ : Fin m, F (finCongr heq.symm (Fin.natAdd m ℓ)) := Fin.sum_univ_add _
    _ = ∑ ℓ : Fin m, (F ⟨ℓ.val, by omega⟩ + F ⟨ℓ.val + m, by omega⟩) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg₂ (· + ·) ?_ ?_
        · exact congrArg F (Fin.ext (by simp))
        · exact congrArg F (Fin.ext (by simp [Nat.add_comm]))

/-- Compressing `spectralCirculant (2 * m) h` by `evenDownsample m` yields
`spectralCirculant m (PaperLib.AddCircle.dyadicFold h)`. -/
theorem evenDownsample_mul_spectralCirculant_mul_transpose (m : ℕ) [NeZero m]
    (h : C(AddCircle (2 * Real.pi), ℂ)) :
    evenDownsample m * spectralCirculant (2 * m) h * (evenDownsample m)ᵀ =
      spectralCirculant m (AddCircle.dyadicFold h) := by
  have hsq2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  have hmid : evenDownsample m * spectralCirculant (2 * m) h * (evenDownsample m)ᵀ =
      ((evenDownsample m * (posDFTMatrix (2 * m))ᴴ) *
        diagonal (fun j : Fin (2 * m) ↦ h (AddCircle.fourierGridNode (2 * m) j))) *
        (posDFTMatrix (2 * m) * (evenDownsample m)ᵀ) := by
    rw [spectralCirculant_def]; simp only [Matrix.mul_assoc]
  rw [hmid, spectralCirculant_def]; ext r s
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_two_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [mul_diagonal, evenDownsample_mul_conjTranspose_posDFTMatrix,
    posDFTMatrix_mul_transpose_evenDownsample_apply, AddCircle.dyadicFold_apply_fourierGridNode]
  have hmod1 : (⟨ℓ.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ℓ :=
    Fin.ext (Nat.mod_eq_of_lt ℓ.isLt)
  have hmod2 : (⟨(ℓ.val + m) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ℓ :=
    Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.isLt])
  rw [hmod1, hmod2]
  calc ((Real.sqrt 2 : ℂ))⁻¹ * (posDFTMatrix m)ᴴ r ℓ *
          h (AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩) *
          (((Real.sqrt 2 : ℂ))⁻¹ * posDFTMatrix m ℓ s) +
        ((Real.sqrt 2 : ℂ))⁻¹ * (posDFTMatrix m)ᴴ r ℓ *
          h (AddCircle.fourierGridNode (2 * m) ⟨ℓ.val + m, by omega⟩) *
          (((Real.sqrt 2 : ℂ))⁻¹ * posDFTMatrix m ℓ s)
      = (posDFTMatrix m)ᴴ r ℓ * ((((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) *
          (h (AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩) +
            h (AddCircle.fourierGridNode (2 * m) ⟨ℓ.val + m, by omega⟩))) *
          posDFTMatrix m ℓ s := by ring
    _ = (posDFTMatrix m)ᴴ r ℓ * ((2 : ℂ)⁻¹ *
          (h (AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩) +
            h (AddCircle.fourierGridNode (2 * m) ⟨ℓ.val + m, by omega⟩))) *
          posDFTMatrix m ℓ s := by rw [hsq2]

/-- Petrov–Galerkin coarse circulant identity: restricting `spectralCirculant (2 * m) f` via left
transfer symbol `p₁` and right transfer symbol `p₂` produces the coarse spectral circulant with
folded symbol `PaperLib.AddCircle.dyadicFold (star p₁ * f * p₂)`. -/
theorem petrovGalerkin_spectralCirculant (m : ℕ) [NeZero m]
    (p₁ f p₂ : C(AddCircle (2 * Real.pi), ℂ)) :
    (circulantProlongation m p₁)ᴴ * spectralCirculant (2 * m) f * circulantProlongation m p₂ =
      spectralCirculant m (AddCircle.dyadicFold (star p₁ * f * p₂)) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  calc (circulantProlongation m p₁)ᴴ * spectralCirculant (2 * m) f * circulantProlongation m p₂
      = evenDownsample m * (spectralCirculant (2 * m) (star p₁) *
          spectralCirculant (2 * m) f * spectralCirculant (2 * m) p₂) * (evenDownsample m)ᵀ := by
        rw [conjTranspose_circulantProlongation, conjTranspose_spectralCirculant,
          circulantProlongation_def]; simp only [Matrix.mul_assoc]
    _ = evenDownsample m * spectralCirculant (2 * m) (star p₁ * f * p₂) *
          (evenDownsample m)ᵀ := by rw [← spectralCirculant_mul, ← spectralCirculant_mul]
    _ = spectralCirculant m (AddCircle.dyadicFold (star p₁ * f * p₂)) :=
        evenDownsample_mul_spectralCirculant_mul_transpose m _

/-- The Gram matrix `P_m(p)ᴴ * P_m(p)` of `circulantProlongation m p` is the coarse spectral
circulant generated by `PaperLib.AddCircle.dyadicFold (star p * p)`. -/
theorem conjTranspose_circulantProlongation_mul_self (m : ℕ) [NeZero m]
    (p : C(AddCircle (2 * Real.pi), ℂ)) :
    (circulantProlongation m p)ᴴ * circulantProlongation m p =
      spectralCirculant m (AddCircle.dyadicFold (star p * p)) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  simpa [spectralCirculant_one] using petrovGalerkin_spectralCirculant m p 1 p

/-- If `‖p(θ)‖^2 + ‖p(θ + π)‖^2 > 0` for all `θ : ℝ`, then the prolongation Gram matrix
`(circulantProlongation m p)ᴴ * circulantProlongation m p` is Hermitian positive definite. -/
theorem posDef_conjTranspose_circulantProlongation_mul_self (m : ℕ) [NeZero m]
    {p : C(AddCircle (2 * Real.pi), ℂ)}
    (hp : ∀ θ : ℝ, 0 < ‖p (θ : AddCircle (2 * Real.pi))‖ ^ 2 +
      ‖p ((θ + Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ ^ 2) :
    ((circulantProlongation m p)ᴴ * circulantProlongation m p).PosDef := by
  rw [conjTranspose_circulantProlongation_mul_self, posDef_spectralCirculant_iff]; intro j
  have hnorm (x : AddCircle (2 * Real.pi)) : (star p * p) x = ((‖p x‖ ^ 2 : ℝ) : ℂ) := by
    change star (p x) * p x = ((‖p x‖ ^ 2 : ℝ) : ℂ)
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [AddCircle.fourierGridNode_def, AddCircle.dyadicFold_coe, hnorm, hnorm]
  set θ₀ : ℝ := (2 * Real.pi * (j : ℝ) / (m : ℝ)) / 2
  have hval : (2 : ℂ)⁻¹ * (((‖p (θ₀ : AddCircle (2 * Real.pi))‖ ^ 2 : ℝ) : ℂ) +
      ((‖p ((θ₀ + Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ ^ 2 : ℝ) : ℂ)) =
      (((‖p (θ₀ : AddCircle (2 * Real.pi))‖ ^ 2 +
        ‖p ((θ₀ + Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ ^ 2) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, half_pos (hp θ₀)⟩

/-- If `‖p(θ)‖^2 + ‖p(θ + π)‖^2 > 0` for all `θ : ℝ`, then `circulantProlongation m p` has full
column rank (`mulVec` is injective). -/
theorem injective_mulVec_circulantProlongation (m : ℕ) [NeZero m]
    {p : C(AddCircle (2 * Real.pi), ℂ)}
    (hp : ∀ θ : ℝ, 0 < ‖p (θ : AddCircle (2 * Real.pi))‖ ^ 2 +
      ‖p ((θ + Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ ^ 2) :
    Function.Injective (circulantProlongation m p).mulVec := by
  have hpd := posDef_conjTranspose_circulantProlongation_mul_self m hp
  rw [posDef_iff_dotProduct_mulVec] at hpd
  intro u v huv
  by_contra hne
  have hw : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hpos := hpd.2 hw
  have hzero : ((circulantProlongation m p)ᴴ * circulantProlongation m p) *ᵥ (u - v) = 0 := by
    rw [← mulVec_mulVec, mulVec_sub, huv, sub_self, mulVec_zero]
  rw [hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### 5. Concrete non-vacuity witness on `Fin 4 → Fin 2` -/

private lemma fourier_one_add_neg_one_coe (θ : ℝ) :
    fourier (T := 2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi)) +
      fourier (T := 2 * Real.pi) (-1) (θ : AddCircle (2 * Real.pi)) =
      2 * (Real.cos θ : ℂ) := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [fourier_coe_apply, fourier_coe_apply]
  have hpos : 2 * (Real.pi : ℂ) * Complex.I * ↑(1 : ℤ) * (θ : ℂ) / ↑(2 * Real.pi) =
      (θ : ℂ) * Complex.I := by push_cast; field_simp [h2pi]
  have hneg : 2 * (Real.pi : ℂ) * Complex.I * ↑(-1 : ℤ) * (θ : ℂ) / ↑(2 * Real.pi) =
      (-(θ : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [h2pi]
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- Concrete non-vacuity witness on `m = 2` (`Fin 4 → Fin 2`): the linear interpolation symbol
`p(θ) = 1 + cos θ` and periodic discrete Laplacian symbol `f(θ) = 2 - 2 cos θ` both belong to
`PaperLib.AddCircle.trigPolySubmodule 1`, satisfy `‖p(θ)‖^2 + ‖p(θ + π)‖^2 ≥ 2 > 0`, fold via
`PaperLib.AddCircle.dyadicFold (star p * f * p) = (1 / 2) • f`, and yield full-rank prolongation
and exact `(1 / 2)`-scaled coarse Galerkin Laplacian on `Fin 2`. -/
theorem exists_petrovGalerkin_linearProlongation_fin2 :
    ∃ p f : C(AddCircle (2 * Real.pi), ℂ),
      p ∈ AddCircle.trigPolySubmodule 1 ∧
      f ∈ AddCircle.trigPolySubmodule 1 ∧
      (∀ θ : ℝ, 0 < ‖p (θ : AddCircle (2 * Real.pi))‖ ^ 2 +
        ‖p ((θ + Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ ^ 2) ∧
      AddCircle.dyadicFold (star p * f * p) = (1 / 2 : ℂ) • f ∧
      (circulantProlongation 2 p)ᴴ * spectralCirculant 4 f * circulantProlongation 2 p =
        (1 / 2 : ℂ) • spectralCirculant 2 f ∧
      ((circulantProlongation 2 p)ᴴ * circulantProlongation 2 p).PosDef ∧
      Function.Injective (circulantProlongation 2 p).mulVec := by
  let e1 := fourier (T := 2 * Real.pi) 1 + fourier (T := 2 * Real.pi) (-1)
  let p : C(AddCircle (2 * Real.pi), ℂ) := 1 + (1 / 2 : ℂ) • e1
  let f : C(AddCircle (2 * Real.pi), ℂ) := (2 : ℂ) • 1 - e1
  have he1 : e1 ∈ AddCircle.trigPolySubmodule 1 :=
    Submodule.add_mem _ (AddCircle.fourier_mem_trigPolySubmodule (by norm_num))
      (AddCircle.fourier_mem_trigPolySubmodule (by norm_num))
  have hp_mem : p ∈ AddCircle.trigPolySubmodule 1 :=
    Submodule.add_mem _ (AddCircle.one_mem_trigPolySubmodule 1) (Submodule.smul_mem _ _ he1)
  have hf_mem : f ∈ AddCircle.trigPolySubmodule 1 :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (AddCircle.one_mem_trigPolySubmodule 1)) he1
  have he1_coe (θ : ℝ) : e1 (θ : AddCircle (2 * Real.pi)) = 2 * (Real.cos θ : ℂ) := by
    change fourier 1 _ + fourier (-1) _ = _
    exact fourier_one_add_neg_one_coe θ
  have hp_coe (θ : ℝ) : p (θ : AddCircle (2 * Real.pi)) = ((1 + Real.cos θ : ℝ) : ℂ) := by
    simp only [p, ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
      smul_eq_mul, he1_coe]; push_cast; ring
  have hf_coe (θ : ℝ) : f (θ : AddCircle (2 * Real.pi)) = ((2 - 2 * Real.cos θ : ℝ) : ℂ) := by
    simp only [f, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, he1_coe]; push_cast; ring
  have hp_pos (θ : ℝ) : 0 < ‖p (θ : AddCircle (2 * Real.pi))‖ ^ 2 +
      ‖p ((θ + Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ ^ 2 := by
    rw [hp_coe, hp_coe, Real.cos_add_pi, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg (Real.cos θ)]
  have hfold : AddCircle.dyadicFold (star p * f * p) = (1 / 2 : ℂ) • f := by
    ext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [AddCircle.dyadicFold_coe, ContinuousMap.smul_apply, smul_eq_mul, hf_coe]
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, hp_coe, hf_coe, RCLike.star_def,
      Complex.conj_ofReal, Real.cos_add_pi]
    have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2; exact h2
    rw [hcos]; push_cast; ring
  refine ⟨p, f, hp_mem, hf_mem, hp_pos, hfold, ?_,
    posDef_conjTranspose_circulantProlongation_mul_self 2 hp_pos,
    injective_mulVec_circulantProlongation 2 hp_pos⟩
  change (circulantProlongation 2 p)ᴴ * spectralCirculant (2 * 2) f * circulantProlongation 2 p = _
  rw [petrovGalerkin_spectralCirculant 2 p f p, hfold, spectralCirculant_smul]

end Matrix

end PaperLib
