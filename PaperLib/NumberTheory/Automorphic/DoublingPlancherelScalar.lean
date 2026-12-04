module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Doubling Zeta Factors, Spherical Plancherel Measures, and Schur Formal Degrees

Local harmonic-analytic foundations for the Piatetski-Shapiro–Rallis doubling method, J.-S. Li's
sesquilinear theta inner product, unramified spherical Plancherel probability densities without
inverting Macdonald's Poincaré polynomial, and Schur orthogonality formal degrees.

## Main declarations

- `LocalThetaTriple`, `thetaIntertwiner`, `liThetaInner`, `normalizedLocalDoubling`,
  `HasNonzeroThetaLift`, `hasNonzeroThetaLift_iff_re_pos`
- `quasiSplitUnitaryRank`, `indefiniteUnitarySplitRank`, `doublingCriticalPoint`,
  `doublingCriticalPoint_eq_nat_half`, `IsAdmissibleDoubling`
- `rankOneSphericalPlancherel`, `intervalIntegral_rankOneSphericalPlancherel`,
  `rankTwoSphericalPlancherel`, `intervalIntegral_rankTwoSphericalPlancherel`,
  `selfDualGaussianHaar`, `rankTwoGaussianHaar`
- `localDoublingDenom`, `localDoublingDenom_pos`, `localStandardLVal`, `unnormalizedLocalDoubling`,
  `liThetaInner_conj_symm`, `norm_apply_pow_four_le_liThetaInner_re`
- `formalDegree`, `schur_orthogonality_of_scalar_intertwiner`
- `swapThetaTriple`, `trialityThetaTriple`, `signTwistedThetaTriple`

## Source correspondence

- W. T. Gan and A. Ichino, *Formal degrees and local theta correspondence*, Invent. Math. 195
  (2014), 509–672.
- W. T. Gan, Y. Qiu, and S. Takeda, *The regularized Siegel–Weil formula (the second term
  identity) and the Rallis inner product formula*, Invent. Math. 198 (2014), 739–831.
- J.-S. Li, *Singular unitary representations of classical groups*, Invent. Math. 97 (1989),
  237–255.
- I. G. Macdonald, *Spherical Functions on a Group of p-adic Type*, Ramanujan Institute, 1971.
-/

@[expose] public section

namespace NumberTheory.Automorphic.DoublingPlancherelScalar

/-! ## Local Theta Triples and Howe Intertwining Positivity -/

/-- Local unitary-Weil doubling triple on a compact or finite group `G` acting by unitary linear
isometric equivalences on a source representation `H` of Hermitian rank `sourceDim` and a
Weil-Schwartz module `S` attached to a skew-Hermitian form of rank `targetDim`, calibrated at
residue parameter `resCard` and positive Gan-Ichino Plancherel scale `plancherelScale`. -/
structure LocalThetaTriple (G H S : Type*) [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] where
  /-- Dimension `m` of the source Hermitian form `V`. -/
  sourceDim : ℕ
  /-- Dimension `r` of the target skew-Hermitian form `W`. -/
  targetDim : ℕ
  /-- Local residue cardinality `q_v > 1` at a nonarchimedean place. -/
  resCard : ℝ
  /-- Unitary representation `π_v : G →* (H ≃ₗᵢ[ℂ] H)` on the source Hilbert module `H`. -/
  unitaryRep : G →* (H ≃ₗᵢ[ℂ] H)
  /-- Unitary Weil representation `ω_v : G →* (S ≃ₗᵢ[ℂ] S)` on the oscillator module `S`. -/
  weilRep : G →* (S ≃ₗᵢ[ℂ] S)
  /-- Positive Plancherel proportionality scalar calibrating `Z_v^#` against `I_v`. -/
  plancherelScale : ℝ

/-- Extensionality lemma for `LocalThetaTriple`. -/
@[scoped ext]
theorem LocalThetaTriple.ext {G H S : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {D₁ D₂ : LocalThetaTriple G H S}
    (hsrc : D₁.sourceDim = D₂.sourceDim) (htgt : D₁.targetDim = D₂.targetDim)
    (hres : D₁.resCard = D₂.resCard) (hunit : D₁.unitaryRep = D₂.unitaryRep)
    (hweil : D₁.weilRep = D₂.weilRep) (hscale : D₁.plancherelScale = D₂.plancherelScale) :
    D₁ = D₂ := by
  cases D₁
  cases D₂
  congr

/-- Critical Piatetski-Shapiro-Rallis doubling point `s₀ = (r - m) / 2`. -/
noncomputable def doublingCriticalPoint (m r : ℕ) : ℝ := ((r : ℝ) - (m : ℝ)) / 2

/-- Evaluation of `doublingCriticalPoint` at source rank `m` and target rank `r`. -/
@[scoped simp]
theorem doublingCriticalPoint_apply (m r : ℕ) :
    doublingCriticalPoint m r = ((r : ℝ) - (m : ℝ)) / 2 := rfl

/-- Unnormalized local doubling Euler denominator
`d_{m,v}((r - m)/2) = ∏_{j=0}^{m-1} (1 - η^{r - j} / q^{r - j})⁻¹`. -/
noncomputable def localDoublingDenom (m r : ℕ) (q : ℝ) (η : ℝ) : ℝ :=
  ∏ j ∈ Finset.range m, (1 - η ^ (r - j) / q ^ (r - j))⁻¹

/-- Haar-averaged Howe intertwining operator `P_{v, φ} : H →ₗ[ℂ] S` defined by
`P_{v, φ}(u) = |G|⁻¹ • ∑_{g ∈ G} ⟪π(g) v, u⟫_H • ω(g) φ`. -/
noncomputable def thetaIntertwiner {G H S : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (D : LocalThetaTriple G H S) (v : H) (φ : S) : H →ₗ[ℂ] S where
  toFun u := ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, inner ℂ (D.unitaryRep g v) u • D.weilRep g φ
  map_add' u₁ u₂ := by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c u := by
    simp only [inner_smul_right, RingHom.id_apply, mul_smul, ← Finset.smul_sum]
    rw [smul_comm]

/-- Pointwise evaluation formula for the Haar-averaged Howe intertwiner `thetaIntertwiner`. -/
theorem thetaIntertwiner_apply {G H S : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (D : LocalThetaTriple G H S) (v : H) (φ : S) (u : H) :
    thetaIntertwiner D v φ u =
      ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, inner ℂ (D.unitaryRep g v) u • D.weilRep g φ := rfl

/-- J.-S. Li's local theta sesquilinear inner product `I_v(v₁, v₂, φ₁, φ₂)`. -/
noncomputable def liThetaInner {G H S : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (D : LocalThetaTriple G H S) (v₁ v₂ : H) (φ₁ φ₂ : S) : ℂ :=
  inner ℂ φ₂ (thetaIntertwiner D v₁ φ₁ v₂)

/-- Definitional evaluation of `liThetaInner` via `thetaIntertwiner`. -/
@[scoped simp]
theorem liThetaInner_apply {G H S : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (D : LocalThetaTriple G H S) (v₁ v₂ : H) (φ₁ φ₂ : S) :
    liThetaInner D v₁ v₂ φ₁ φ₂ = inner ℂ φ₂ (thetaIntertwiner D v₁ φ₁ v₂) := rfl

/-- Normalized Gan-Ichino local doubling factor `Z_v^#(v₁, v₂, φ₁, φ₂)`. -/
noncomputable def normalizedLocalDoubling {G H S : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (D : LocalThetaTriple G H S) (v₁ v₂ : H) (φ₁ φ₂ : S) : ℂ :=
  (D.plancherelScale : ℂ) * liThetaInner D v₁ v₂ φ₁ φ₂

/-- Definitional evaluation of `normalizedLocalDoubling` via `liThetaInner`. -/
@[scoped simp]
theorem normalizedLocalDoubling_apply {G H S : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (D : LocalThetaTriple G H S) (v₁ v₂ : H) (φ₁ φ₂ : S) :
    normalizedLocalDoubling D v₁ v₂ φ₁ φ₂ =
      (D.plancherelScale : ℂ) * liThetaInner D v₁ v₂ φ₁ φ₂ := rfl

/-- Nonvanishing predicate `θ_{W_v}(π_v) ≠ 0` for the local Howe theta correspondence. -/
def HasNonzeroThetaLift {G H S : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (D : LocalThetaTriple G H S) : Prop :=
  ∃ T : H →ₗ[ℂ] S, T ≠ 0 ∧ ∀ (g : G) (u : H), T (D.unitaryRep g u) = D.weilRep g (T u)

/-- Every Haar-averaged operator `thetaIntertwiner D v φ` intertwines `D.unitaryRep` and
`D.weilRep`. -/
theorem thetaIntertwiner_equivariant {G H S : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (D : LocalThetaTriple G H S) (v : H) (φ : S) (h : G) (u : H) :
    thetaIntertwiner D v φ (D.unitaryRep h u) = D.weilRep h (thetaIntertwiner D v φ u) := by
  rw [thetaIntertwiner_apply, thetaIntertwiner_apply, LinearIsometryEquiv.map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ ?_
  intro g
  change inner ℂ (D.unitaryRep g v) (D.unitaryRep h u) • D.weilRep g φ =
    D.weilRep h (inner ℂ (D.unitaryRep (h⁻¹ * g) v) u • D.weilRep (h⁻¹ * g) φ)
  rw [LinearIsometryEquiv.map_smul]
  have hunit : inner ℂ (D.unitaryRep g v) (D.unitaryRep h u) =
      inner ℂ (D.unitaryRep (h⁻¹ * g) v) u := by
    have hiso := (D.unitaryRep h).inner_map_map (D.unitaryRep (h⁻¹ * g) v) u
    have hm := D.unitaryRep.map_mul h (h⁻¹ * g)
    rw [mul_inv_cancel_left] at hm
    have hact : D.unitaryRep h (D.unitaryRep (h⁻¹ * g) v) = D.unitaryRep g v :=
      LinearIsometryEquiv.congr_fun hm.symm v
    rw [hact] at hiso
    exact hiso
  have hweil : D.weilRep h (D.weilRep (h⁻¹ * g) φ) = D.weilRep g φ := by
    have hm := D.weilRep.map_mul h (h⁻¹ * g)
    rw [mul_inv_cancel_left] at hm
    exact LinearIsometryEquiv.congr_fun hm.symm φ
  rw [hunit, hweil]

/-- Diagonal Hilbert-Schmidt identity expressing `liThetaInner D v v φ φ` as the sum of squared
norms of `thetaIntertwiner D v φ` along any finite orthonormal basis `b` of `H`. -/
theorem liThetaInner_self_eq_sum_norm_sq {G H S ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (b : OrthonormalBasis ι ℂ H) (D : LocalThetaTriple G H S) (v : H) (φ : S) :
    liThetaInner D v v φ φ = ∑ i : ι, ((‖thetaIntertwiner D v φ (b i)‖ : ℝ) : ℂ) ^ 2 := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : ∀ g : G, inner ℂ φ (thetaIntertwiner D v φ v) =
      inner ℂ (D.weilRep g φ) (thetaIntertwiner D v φ (D.unitaryRep g v)) := by
    intro g
    rw [thetaIntertwiner_equivariant]
    exact ((D.weilRep g).inner_map_map φ (thetaIntertwiner D v φ v)).symm
  have havg : liThetaInner D v v φ φ = (Fintype.card G : ℂ)⁻¹ *
      ∑ g : G, inner ℂ (D.weilRep g φ) (thetaIntertwiner D v φ (D.unitaryRep g v)) := by
    change inner ℂ φ (thetaIntertwiner D v φ v) = _
    simp_rw [← hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hcard]
  rw [havg]
  have hexp : ∀ g : G, inner ℂ (D.weilRep g φ) (thetaIntertwiner D v φ (D.unitaryRep g v)) =
      ∑ i : ι, inner ℂ (b i) (D.unitaryRep g v) *
        inner ℂ (D.weilRep g φ) (thetaIntertwiner D v φ (b i)) := by
    intro g
    conv_lhs => rw [← b.sum_repr' (D.unitaryRep g v)]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    rw [LinearMap.map_smul, inner_smul_right]
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  have hself : inner ℂ (thetaIntertwiner D v φ (b i)) (thetaIntertwiner D v φ (b i)) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, inner ℂ (b i) (D.unitaryRep g v) *
        inner ℂ (D.weilRep g φ) (thetaIntertwiner D v φ (b i)) := by
    conv_lhs =>
      rw [show inner ℂ (thetaIntertwiner D v φ (b i)) (thetaIntertwiner D v φ (b i)) =
        inner ℂ (((Fintype.card G : ℂ)⁻¹) •
          ∑ g : G, inner ℂ (D.unitaryRep g v) (b i) • D.weilRep g φ)
          (thetaIntertwiner D v φ (b i)) by rfl]
    rw [inner_smul_left, sum_inner]
    simp only [map_inv₀, RCLike.conj_natCast]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro g _hg
    rw [inner_smul_left, inner_conj_symm]
  rw [← hself, inner_self_eq_norm_sq_to_K]
  rfl

private lemma sum_inner_apply_thetaIntertwiner
    {G H S ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (b : OrthonormalBasis ι ℂ H) (D : LocalThetaTriple G H S)
    (T : H →ₗ[ℂ] S) (hTeq : ∀ (g : G) (u : H), T (D.unitaryRep g u) = D.weilRep g (T u))
    (v : H) :
    ∑ i : ι, inner ℂ (T (b i)) (thetaIntertwiner D v (T v) (b i)) = ((‖T v‖ : ℝ) : ℂ) ^ 2 := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hstep : ∀ i : ι, inner ℂ (T (b i)) (thetaIntertwiner D v (T v) (b i)) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, inner ℂ (D.unitaryRep g v) (b i) * inner ℂ (T (b i)) (D.weilRep g (T v)) := by
    intro i
    rw [thetaIntertwiner_apply, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro g _hg
    rw [inner_smul_right]
  simp_rw [hstep, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hg : ∀ g : G,
      ∑ i : ι, inner ℂ (D.unitaryRep g v) (b i) * inner ℂ (T (b i)) (D.weilRep g (T v)) =
        ((‖T v‖ : ℝ) : ℂ) ^ 2 := by
    intro g
    have hsumT : ∑ i : ι, inner ℂ (D.unitaryRep g v) (b i) * inner ℂ (T (b i)) (D.weilRep g (T v)) =
        inner ℂ (T (D.unitaryRep g v)) (D.weilRep g (T v)) := by
      conv_rhs => rw [← b.sum_repr' (D.unitaryRep g v)]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl ?_
      intro i _hi
      rw [LinearMap.map_smul, inner_smul_left, inner_conj_symm]
    rw [hsumT, hTeq g v, LinearIsometryEquiv.inner_map_map, inner_self_eq_norm_sq_to_K]
    rfl
  simp_rw [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]

private lemma liThetaInner_self_eq_ofReal_sum
    {G H S ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (b : OrthonormalBasis ι ℂ H) (D : LocalThetaTriple G H S) (v : H) (φ : S) :
    liThetaInner D v v φ φ = ((∑ i : ι, ‖thetaIntertwiner D v φ (b i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [liThetaInner_self_eq_sum_norm_sq b D v φ]
  push_cast
  rfl

/-- Local theta-lift nonvanishing criterion: `HasNonzeroThetaLift D` holds if and only if the
normalized diagonal doubling factor `normalizedLocalDoubling D v v φ φ` is real and strictly
positive for some vectors `v : H` and `φ : S`. -/
theorem hasNonzeroThetaLift_iff_re_pos
    {G H S ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (b : OrthonormalBasis ι ℂ H) (D : LocalThetaTriple G H S)
    (hscale : 0 < D.plancherelScale) :
    HasNonzeroThetaLift D ↔
      ∃ (v : H) (φ : S), 0 < (normalizedLocalDoubling D v v φ φ).re ∧
        (normalizedLocalDoubling D v v φ φ).im = 0 := by
  constructor
  · rintro ⟨T, hTne, hTeq⟩
    have hex : ∃ v : H, T v ≠ 0 := by
      by_contra hall
      apply hTne
      ext x
      exact not_ne_iff.mp (not_exists.mp hall x)
    rcases hex with ⟨v, hTv⟩
    refine ⟨v, T v, ?_, ?_⟩
    · have hpair := sum_inner_apply_thetaIntertwiner b D T hTeq v
      have hne : ∃ i : ι, thetaIntertwiner D v (T v) (b i) ≠ 0 := by
        by_contra hzero
        have hall : ∀ i : ι, thetaIntertwiner D v (T v) (b i) = 0 :=
          fun i => not_ne_iff.mp (not_exists.mp hzero i)
        simp only [hall, inner_zero_right, Finset.sum_const_zero] at hpair
        have hnorm_pos : (0 : ℝ) < ‖T v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTv)
        have hcast : (((‖T v‖ ^ 2 : ℝ) : ℂ)) = 0 := by simpa [Complex.ofReal_pow] using hpair.symm
        exact hnorm_pos.ne' (Complex.ofReal_eq_zero.mp hcast)
      rcases hne with ⟨i₀, hi₀⟩
      unfold normalizedLocalDoubling
      rw [liThetaInner_self_eq_ofReal_sum b D v (T v), ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos hscale (Finset.sum_pos' (fun _i _hi => sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩)
    · unfold normalizedLocalDoubling
      rw [liThetaInner_self_eq_ofReal_sum b D v (T v), ← Complex.ofReal_mul, Complex.ofReal_im]
  · rintro ⟨v, φ, hpos, _him⟩
    refine ⟨thetaIntertwiner D v φ, ?_, thetaIntertwiner_equivariant D v φ⟩
    intro hzero
    unfold normalizedLocalDoubling liThetaInner at hpos
    rw [hzero, LinearMap.zero_apply, inner_zero_right, mul_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

/-! ## Unitary Relative Split Ranks and Parity Calibration -/

/-- Relative split rank `⌊m / 2⌋` of a quasi-split unitary group `U(m)` in dimension `m`. -/
def quasiSplitUnitaryRank (m : ℕ) : ℕ := m / 2

/-- Evaluation of `quasiSplitUnitaryRank` as `m / 2`. -/
@[scoped simp]
theorem quasiSplitUnitaryRank_apply (m : ℕ) : quasiSplitUnitaryRank m = m / 2 := rfl

/-- A doubled quasi-split unitary group `U(2m) = U(m, m)` has relative split rank `m`. -/
theorem quasiSplitUnitaryRank_doubled (m : ℕ) : quasiSplitUnitaryRank (2 * m) = m := by
  rw [quasiSplitUnitaryRank_apply]
  omega

/-- For `m ≥ 2`, the relative split rank `⌊m / 2⌋` of `U(m)` is strictly smaller than `m`. -/
theorem quasiSplitUnitaryRank_lt_dim {m : ℕ} (hm : 2 ≤ m) : quasiSplitUnitaryRank m < m := by
  rw [quasiSplitUnitaryRank_apply]
  omega

/-- Relative real or Witt split rank `min(p, q)` of an indefinite unitary group `U(p, q)`. -/
def indefiniteUnitarySplitRank (p q : ℕ) : ℕ := min p q

/-- Evaluation of `indefiniteUnitarySplitRank` as `min p q`. -/
@[scoped simp]
theorem indefiniteUnitarySplitRank_apply (p q : ℕ) : indefiniteUnitarySplitRank p q = min p q := rfl

/-- A split-signature doubled unitary group `U(m, m)` has Witt split rank equal to `m`. -/
theorem indefiniteUnitarySplitRank_doubled (m : ℕ) : indefiniteUnitarySplitRank m m = m :=
  min_self m

/-- The Witt split rank `min(p, q)` is bounded above by the quasi-split rank `⌊(p + q) / 2⌋`. -/
theorem indefiniteUnitarySplitRank_le_quasiSplit (p q : ℕ) :
    indefiniteUnitarySplitRank p q ≤ quasiSplitUnitaryRank (p + q) := by
  rw [indefiniteUnitarySplitRank_apply, quasiSplitUnitaryRank_apply]
  omega

/-- At equal ranks `m = r`, `doublingCriticalPoint m m = 0`, and `0 ≤ s₀ ↔ m ≤ r` in general. -/
theorem doublingCriticalPoint_self_and_nonneg_iff (m r : ℕ) :
    doublingCriticalPoint m m = 0 ∧ (0 ≤ doublingCriticalPoint m r ↔ m ≤ r) := by
  rw [doublingCriticalPoint_apply, doublingCriticalPoint_apply, sub_self, zero_div]
  refine ⟨rfl, ⟨fun h ↦ ?_, fun hmr ↦ ?_⟩⟩
  · have hsub : (0 : ℝ) ≤ (r : ℝ) - (m : ℝ) := by linarith
    exact Nat.cast_le.mp (sub_nonneg.mp hsub)
  · have hle : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hmr
    linarith

/-- Parity-calibrated integrality of `doublingCriticalPoint`: when `m ≤ r` and `Even (r - m)`,
`s₀ = (r - m) / 2` coincides with the natural-number quotient `((r - m) / 2 : ℕ)` cast to `ℝ`. -/
theorem doublingCriticalPoint_eq_nat_half {m r : ℕ} (hmr : m ≤ r) (heven : Even (r - m)) :
    doublingCriticalPoint m r = (((r - m) / 2 : ℕ) : ℝ) := by
  rcases heven with ⟨k, hk⟩
  have hdiv : (k + k) / 2 = k := by omega
  rw [doublingCriticalPoint_apply, ← Nat.cast_sub hmr, hk, hdiv]
  push_cast
  ring

/-- Opposite-parity half-integrality of `doublingCriticalPoint`: when `m ≤ r` and `Odd (r - m)`,
`s₀ = ((r - m) / 2 : ℕ) + 1 / 2`. -/
theorem doublingCriticalPoint_eq_nat_half_add_half {m r : ℕ} (hmr : m ≤ r) (hodd : Odd (r - m)) :
    doublingCriticalPoint m r = (((r - m) / 2 : ℕ) : ℝ) + 1 / 2 := by
  rcases hodd with ⟨k, hk⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [doublingCriticalPoint_apply, ← Nat.cast_sub hmr, hk, hdiv]
  push_cast
  ring

/-- Admissibility predicate for a same-parity unitary local doubling triple (`m ≥ 2`, `m ≤ r`,
`Even (r - m)`, `q_v > 1`, and `plancherelScale > 0`). -/
def IsAdmissibleDoubling {G H S : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (D : LocalThetaTriple G H S) : Prop :=
  2 ≤ D.sourceDim ∧ D.sourceDim ≤ D.targetDim ∧ Even (D.targetDim - D.sourceDim) ∧
    1 < D.resCard ∧ 0 < D.plancherelScale

/-! ## Spherical Plancherel Probability Densities and Self-Dual Gaussian Haar Measures -/

/-- Denominator `1 - 2 q⁻¹ cos φ + q⁻²` of the unramified rank-1 spherical c-function norm square
at Satake angle `φ = 2θ`. -/
noncomputable def rankOnePlancherelDenom (q φ : ℝ) : ℝ :=
  1 - 2 * q⁻¹ * Real.cos φ + (q⁻¹) ^ 2

/-- Uniform positive lower bound `1 - 2 q⁻¹ cos φ + q⁻² ≥ (1 - q⁻¹)² > 0` and strict positivity
of `1 - q⁻¹ cos φ` on all of `ℝ` whenever `1 < q`. -/
theorem rankOnePlancherelDenom_bounds {q : ℝ} (hq : 1 < q) (φ : ℝ) :
    (1 - q⁻¹) ^ 2 ≤ rankOnePlancherelDenom q φ ∧
      0 < rankOnePlancherelDenom q φ ∧ 0 < 1 - q⁻¹ * Real.cos φ := by
  have hinv_pos : 0 < q⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hq)
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hdiff : 0 ≤ 2 * q⁻¹ * (1 - Real.cos φ) :=
    mul_nonneg (mul_nonneg zero_le_two hinv_pos.le) (sub_nonneg.mpr (Real.cos_le_one φ))
  have hlow : (1 - q⁻¹) ^ 2 ≤ rankOnePlancherelDenom q φ := by
    unfold rankOnePlancherelDenom
    linarith [sq_nonneg (1 - q⁻¹)]
  have hlin : q⁻¹ * Real.cos φ ≤ q⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left (Real.cos_le_one φ) hinv_pos.le
  exact ⟨hlow, lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hinv_lt)) hlow, by linarith⟩

/-- Unramified rank-1 spherical Plancherel probability density on `[0, 2π]` for `q > 1`,
retaining Macdonald's Weyl-normalized Poincaré factor `(1 + q⁻¹) / 2` in the numerator:
`μ_q(θ) = ((1 + q⁻¹) / (4π)) · 4 sin²(θ) / (1 - 2 q⁻¹ cos(2θ) + q⁻²)`. -/
noncomputable def rankOneSphericalPlancherel (q θ : ℝ) : ℝ :=
  ((1 + q⁻¹) / (4 * Real.pi)) *
    (4 * Real.sin θ ^ 2 / (1 - 2 * q⁻¹ * Real.cos (2 * θ) + (q⁻¹) ^ 2))

/-- Vanishing of `rankOneSphericalPlancherel` at the Weyl wall `θ = 0`. -/
@[scoped simp]
theorem rankOneSphericalPlancherel_zero (q : ℝ) : rankOneSphericalPlancherel q 0 = 0 := by
  unfold rankOneSphericalPlancherel
  rw [Real.sin_zero, sq, mul_zero, mul_zero, zero_div, mul_zero]

/-- Weyl-inversion symmetry `μ_q(-θ) = μ_q(θ)` of `rankOneSphericalPlancherel`. -/
@[scoped simp]
theorem rankOneSphericalPlancherel_neg (q θ : ℝ) :
    rankOneSphericalPlancherel q (-θ) = rankOneSphericalPlancherel q θ := by
  unfold rankOneSphericalPlancherel
  rw [Real.sin_neg, neg_sq, mul_neg, Real.cos_neg]

/-- Affine Weyl reflection symmetry `μ_q(π - θ) = μ_q(θ)` of `rankOneSphericalPlancherel`. -/
theorem rankOneSphericalPlancherel_pi_sub (q θ : ℝ) :
    rankOneSphericalPlancherel q (Real.pi - θ) = rankOneSphericalPlancherel q θ := by
  unfold rankOneSphericalPlancherel
  have hcos : Real.cos (2 * (Real.pi - θ)) = Real.cos (2 * θ) := by
    rw [show 2 * (Real.pi - θ) = -(2 * θ) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
  rw [Real.sin_pi_sub, hcos]

/-- Nonnegativity of `rankOneSphericalPlancherel q θ` on `ℝ` and strict positivity off `sin θ = 0`
whenever `1 < q`. -/
theorem rankOneSphericalPlancherel_nonneg_and_pos {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    0 ≤ rankOneSphericalPlancherel q θ ∧
      (Real.sin θ ≠ 0 → 0 < rankOneSphericalPlancherel q θ) := by
  have hpref : 0 < (1 + q⁻¹) / (4 * Real.pi) :=
    div_pos (add_pos zero_lt_one (inv_pos.mpr (lt_trans zero_lt_one hq)))
      (mul_pos (by norm_num) Real.pi_pos)
  have hden : 0 < 1 - 2 * q⁻¹ * Real.cos (2 * θ) + (q⁻¹) ^ 2 :=
    (rankOnePlancherelDenom_bounds hq (2 * θ)).2.1
  unfold rankOneSphericalPlancherel
  refine ⟨mul_nonneg hpref.le (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hden.le), ?_⟩
  exact fun hsin ↦ mul_pos hpref (div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hsin)) hden)

/-- Continuity of `rankOneSphericalPlancherel q` on `ℝ` for `1 < q`. -/
theorem continuous_rankOneSphericalPlancherel {q : ℝ} (hq : 1 < q) :
    Continuous (rankOneSphericalPlancherel q) := by
  unfold rankOneSphericalPlancherel
  refine continuous_const.mul (Continuous.div (continuous_const.mul (Real.continuous_sin.pow 2))
    ((continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id')))).add continuous_const) ?_)
  exact fun θ ↦ (rankOnePlancherelDenom_bounds hq (2 * θ)).2.1.ne'

/-- Periodic harmonic conjugate phase `F_q(φ) = arctan(q⁻¹ sin φ / (1 - q⁻¹ cos φ))`. -/
noncomputable def rankOnePlancherelArc (q φ : ℝ) : ℝ :=
  Real.arctan (q⁻¹ * Real.sin φ / (1 - q⁻¹ * Real.cos φ))

/-- Global derivative `F_q'(φ) = (q⁻¹ cos φ - q⁻²) / (1 - 2 q⁻¹ cos φ + q⁻²)` for `1 < q`. -/
theorem hasDerivAt_rankOnePlancherelArc {q : ℝ} (hq : 1 < q) (φ : ℝ) :
    HasDerivAt (rankOnePlancherelArc q)
      ((q⁻¹ * Real.cos φ - (q⁻¹) ^ 2) / rankOnePlancherelDenom q φ) φ := by
  have hbds := rankOnePlancherelDenom_bounds hq φ
  unfold rankOnePlancherelArc rankOnePlancherelDenom at hbds ⊢
  set r : ℝ := q⁻¹
  have hlin_ne : 1 - r * Real.cos φ ≠ 0 := hbds.2.2.ne'
  have hden_ne : 1 - 2 * r * Real.cos φ + r ^ 2 ≠ 0 := hbds.2.1.ne'
  have hnum_d : HasDerivAt (fun x : ℝ ↦ r * Real.sin x) (r * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul r
  have hden_d : HasDerivAt (fun x : ℝ ↦ 1 - r * Real.cos x) (r * Real.sin φ) φ := by
    convert (hasDerivAt_const φ (1 : ℝ)).sub ((Real.hasDerivAt_cos φ).const_mul r) using 1
    ring
  have harc := (hnum_d.div hden_d hlin_ne).arctan
  refine harc.congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hpyth : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have h1 : 1 + (r * Real.sin φ / (1 - r * Real.cos φ)) ^ 2 =
      (1 - 2 * r * Real.cos φ + r ^ 2) / (1 - r * Real.cos φ) ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hlin_ne)]
    congr 1
    linear_combination r ^ 2 * hpyth
  have h2 : r * Real.cos φ * (1 - r * Real.cos φ) - r * Real.sin φ * (r * Real.sin φ) =
      r * Real.cos φ - r ^ 2 := by linear_combination -(r ^ 2) * hpyth
  rw [h1, h2]
  field_simp [hlin_ne, hden_ne]

/-- Smooth global primitive `G_q(θ)` of `rankOneSphericalPlancherel q` on all of `ℝ`. -/
noncomputable def rankOnePlancherelPrimitive (q θ : ℝ) : ℝ :=
  θ / (2 * Real.pi) - ((1 - q⁻¹) / (4 * Real.pi * q⁻¹)) * rankOnePlancherelArc q (2 * θ)

/-- Global derivative identity `G_q'(θ) = μ_q(θ)` on all of `ℝ` for `1 < q`. -/
theorem hasDerivAt_rankOnePlancherelPrimitive {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    HasDerivAt (rankOnePlancherelPrimitive q) (rankOneSphericalPlancherel q θ) θ := by
  have hbds := rankOnePlancherelDenom_bounds hq (2 * θ)
  have hlin : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi)) (1 / (2 * Real.pi)) θ := by
    simpa [one_div] using (hasDerivAt_id θ).div_const (2 * Real.pi)
  have htwo : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
    simpa [mul_one] using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have harc2 := (hasDerivAt_rankOnePlancherelArc hq (2 * θ)).comp θ htwo
  have hcomb := hlin.sub (harc2.const_mul ((1 - q⁻¹) / (4 * Real.pi * q⁻¹)))
  unfold rankOnePlancherelPrimitive
  refine hcomb.congr_deriv ?_
  have hsin2 : 4 * Real.sin θ ^ 2 = 2 * (1 - Real.cos (2 * θ)) := by
    linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
  unfold rankOneSphericalPlancherel rankOnePlancherelDenom
  rw [hsin2]
  set r : ℝ := q⁻¹
  have hr_ne : r ≠ 0 := inv_ne_zero (lt_trans zero_lt_one hq).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden_ne : 1 - 2 * r * Real.cos (2 * θ) + r ^ 2 ≠ 0 := hbds.2.1.ne'
  field_simp [hr_ne, hpi_ne, hden_ne]
  ring

/-- Unit-mass Plancherel normalization theorem for the unramified rank-1 spherical measure:
for every `q > 1`, `∫_{0}^{2π} μ_q(θ) dθ = 1` without inverting Macdonald's Poincaré constant. -/
theorem intervalIntegral_rankOneSphericalPlancherel {q : ℝ} (hq : 1 < q) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), rankOneSphericalPlancherel q θ) = 1 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := rankOnePlancherelPrimitive q) (f' := rankOneSphericalPlancherel q)
    (fun θ _hθ ↦ hasDerivAt_rankOnePlancherelPrimitive hq θ)
    ((continuous_rankOneSphericalPlancherel hq).intervalIntegrable 0 (2 * Real.pi))
  rw [hftc]
  have hsin4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  have harc0 : rankOnePlancherelArc q (2 * 0) = 0 := by
    unfold rankOnePlancherelArc
    rw [mul_zero, Real.sin_zero, mul_zero, zero_div, Real.arctan_zero]
  have harc2pi : rankOnePlancherelArc q (2 * (2 * Real.pi)) = 0 := by
    unfold rankOnePlancherelArc
    rw [hsin4pi, mul_zero, zero_div, Real.arctan_zero]
  unfold rankOnePlancherelPrimitive
  rw [harc0, harc2pi]
  simp [Real.pi_ne_zero]

/-- Rank-2 split-Levi spherical Plancherel probability density on `[0, 2π] × [0, 2π]`. -/
noncomputable def rankTwoSphericalPlancherel (q₁ q₂ θ₁ θ₂ : ℝ) : ℝ :=
  rankOneSphericalPlancherel q₁ θ₁ * rankOneSphericalPlancherel q₂ θ₂

/-- Nonnegativity and Weyl sign/swap symmetries of `rankTwoSphericalPlancherel`. -/
theorem rankTwoSphericalPlancherel_nonneg_and_weyl {q₁ q₂ : ℝ} (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (θ₁ θ₂ : ℝ) :
    0 ≤ rankTwoSphericalPlancherel q₁ q₂ θ₁ θ₂ ∧
      rankTwoSphericalPlancherel q₁ q₂ (-θ₁) (-θ₂) = rankTwoSphericalPlancherel q₁ q₂ θ₁ θ₂ ∧
      rankTwoSphericalPlancherel q₁ q₁ θ₂ θ₁ = rankTwoSphericalPlancherel q₁ q₁ θ₁ θ₂ := by
  unfold rankTwoSphericalPlancherel
  rw [rankOneSphericalPlancherel_neg, rankOneSphericalPlancherel_neg]
  exact ⟨mul_nonneg (rankOneSphericalPlancherel_nonneg_and_pos hq₁ θ₁).1
    (rankOneSphericalPlancherel_nonneg_and_pos hq₂ θ₂).1, rfl, mul_comm _ _⟩

/-- Exact iterated unit-integral theorem on `[0, 2π] × [0, 2π]` for `rankTwoSphericalPlancherel`. -/
theorem intervalIntegral_rankTwoSphericalPlancherel {q₁ q₂ : ℝ} (hq₁ : 1 < q₁) (hq₂ : 1 < q₂) :
    (∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), rankTwoSphericalPlancherel q₁ q₂ θ₁ θ₂) = 1 := by
  have hinner : ∀ θ₁ : ℝ,
      (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), rankTwoSphericalPlancherel q₁ q₂ θ₁ θ₂) =
        rankOneSphericalPlancherel q₁ θ₁ := by
    intro θ₁
    unfold rankTwoSphericalPlancherel
    rw [intervalIntegral.integral_const_mul, intervalIntegral_rankOneSphericalPlancherel hq₂,
      mul_one]
  simp_rw [hinner]
  exact intervalIntegral_rankOneSphericalPlancherel hq₁

/-- Self-dual Archimedean rank-1 Gaussian density `e^{-π x²}` calibrating real Haar measure. -/
noncomputable def selfDualGaussianHaar (x : ℝ) : ℝ := Real.exp (-Real.pi * x ^ 2)

/-- Value `1` of `selfDualGaussianHaar` at `x = 0`. -/
@[scoped simp]
theorem selfDualGaussianHaar_zero : selfDualGaussianHaar 0 = 1 := by
  unfold selfDualGaussianHaar
  rw [sq, mul_zero, mul_zero, Real.exp_zero]

/-- Even parity `e^{-π (-x)²} = e^{-π x²}` of `selfDualGaussianHaar`. -/
@[scoped simp]
theorem selfDualGaussianHaar_neg (x : ℝ) : selfDualGaussianHaar (-x) = selfDualGaussianHaar x := by
  unfold selfDualGaussianHaar
  rw [neg_sq]

/-- Positivity and exact unit-mass identity `∫_{ℝ} e^{-π x²} dx = 1` for `selfDualGaussianHaar`. -/
theorem integral_selfDualGaussianHaar :
    (∀ x : ℝ, 0 < selfDualGaussianHaar x) ∧ (∫ x : ℝ, selfDualGaussianHaar x) = 1 := by
  refine ⟨fun x ↦ Real.exp_pos _, ?_⟩
  unfold selfDualGaussianHaar
  rw [integral_gaussian Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one]

/-- Self-dual complex/CM rank-2 Gaussian density `e^{-π (x² + y²)}` on `ℝ × ℝ ≅ ℂ`. -/
noncomputable def rankTwoGaussianHaar (x y : ℝ) : ℝ := Real.exp (-Real.pi * (x ^ 2 + y ^ 2))

/-- Value `1` of `rankTwoGaussianHaar` at `(0, 0)`. -/
@[scoped simp]
theorem rankTwoGaussianHaar_zero : rankTwoGaussianHaar 0 0 = 1 := by
  unfold rankTwoGaussianHaar
  simp

/-- Tensor factorization and `U(1) ≅ SO(2)` rotational invariance of `rankTwoGaussianHaar`. -/
theorem rankTwoGaussianHaar_mul_and_rotational (θ x y : ℝ) :
    rankTwoGaussianHaar x y = selfDualGaussianHaar x * selfDualGaussianHaar y ∧
      rankTwoGaussianHaar (Real.cos θ * x - Real.sin θ * y)
        (Real.sin θ * x + Real.cos θ * y) = rankTwoGaussianHaar x y := by
  refine ⟨?_, ?_⟩
  · unfold rankTwoGaussianHaar selfDualGaussianHaar
    rw [← Real.exp_add]
    congr 1
    ring
  · unfold rankTwoGaussianHaar
    congr 1
    linear_combination -Real.pi * (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Iterated and product-measure unit-mass identities for `rankTwoGaussianHaar` on `ℝ × ℝ`. -/
theorem integral_rankTwoGaussianHaar :
    (∫ x : ℝ, ∫ y : ℝ, rankTwoGaussianHaar x y) = 1 ∧
      (∫ p : ℝ × ℝ, rankTwoGaussianHaar p.1 p.2) = 1 := by
  have hfac : ∀ x y : ℝ,
      rankTwoGaussianHaar x y = selfDualGaussianHaar x * selfDualGaussianHaar y :=
    fun x y ↦ (rankTwoGaussianHaar_mul_and_rotational 0 x y).1
  have h1 : (∫ x : ℝ, selfDualGaussianHaar x) = 1 := integral_selfDualGaussianHaar.2
  refine ⟨?_, ?_⟩
  · have hinner : ∀ x : ℝ, (∫ y : ℝ, rankTwoGaussianHaar x y) = selfDualGaussianHaar x := by
      intro x
      simp_rw [hfac]
      rw [MeasureTheory.integral_const_mul, h1, mul_one]
    simp_rw [hinner]
    exact h1
  · simp_rw [hfac]
    change (∫ p : ℝ × ℝ, selfDualGaussianHaar p.1 * selfDualGaussianHaar p.2
      ∂(MeasureTheory.volume.prod MeasureTheory.volume)) = 1
    rw [MeasureTheory.integral_prod_mul, h1, mul_one]

/-! ## Local Doubling Euler Factors, Sesquilinearity, and Gan–Ichino Comparison -/

/-- Empty Euler product normalization `d_{0,v}(r / 2) = 1` at source rank `0`. -/
@[scoped simp]
theorem localDoublingDenom_zero_left (r : ℕ) (q η : ℝ) : localDoublingDenom 0 r q η = 1 :=
  Finset.prod_range_zero _

private lemma localDoublingEulerFactor_pos {k : ℕ} {q η : ℝ}
    (hk : 1 ≤ k) (hq : 1 < q) (hη : |η| ≤ 1) :
    0 < (1 - η ^ k / q ^ k)⁻¹ := by
  have hq_pow : 1 < q ^ k := one_lt_pow₀ hq (by omega)
  have hq_pos : 0 < q ^ k := lt_trans zero_lt_one hq_pow
  have hη_abs : |η ^ k| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg η) hη
  have hη_lt : η ^ k < q ^ k := lt_of_le_of_lt (le_trans (le_abs_self _) hη_abs) hq_pow
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_one hq_pos).mpr hη_lt))

/-- Strict positivity and pole-free holomorphy of `localDoublingDenom m r q η` at `s₀ = (r - m) / 2`
whenever `2 ≤ m ≤ r`, `1 < q`, and `|η| ≤ 1`. -/
theorem localDoublingDenom_pos {m r : ℕ} {q η : ℝ}
    (hm : 2 ≤ m) (hmr : m ≤ r) (hq : 1 < q) (hη : |η| ≤ 1) :
    0 < localDoublingDenom m r q η := by
  rcases Nat.exists_eq_add_of_le hm with ⟨d, rfl⟩
  unfold localDoublingDenom
  refine Finset.prod_pos ?_
  intro j hj
  rw [Finset.mem_range] at hj
  exact localDoublingEulerFactor_pos (by omega) hq hη

/-- Nonvanishing of `localDoublingDenom m r q η` for `2 ≤ m ≤ r`, `1 < q`, and `|η| ≤ 1`. -/
theorem localDoublingDenom_ne_zero {m r : ℕ} {q η : ℝ}
    (hm : 2 ≤ m) (hmr : m ≤ r) (hq : 1 < q) (hη : |η| ≤ 1) :
    localDoublingDenom m r q η ≠ 0 :=
  (localDoublingDenom_pos hm hmr hq hη).ne'

private lemma splitEulerFactor_gt_one {k : ℕ} {q : ℝ} (hk : 1 ≤ k) (hq : 1 < q) :
    1 < (1 - (1 : ℝ) ^ k / q ^ k)⁻¹ := by
  have hq_pow : 1 < q ^ k := one_lt_pow₀ hq (by omega)
  have hq_pos : 0 < q ^ k := lt_trans zero_lt_one hq_pow
  rw [one_pow]
  have hdiv_pos : 0 < 1 / q ^ k := div_pos zero_lt_one hq_pos
  have hdiv_lt : 1 / q ^ k < 1 := (div_lt_one hq_pos).mpr hq_pow
  exact (one_lt_inv₀ (sub_pos.mpr hdiv_lt)).mpr (by linarith)

/-- Split-place lower bound `1 < localDoublingDenom m r q 1` (`2 ≤ m ≤ r`, `1 < q`) and exact inert
evaluation `localDoublingDenom 2 2 3 (-1) = 27 / 32`. -/
theorem localDoublingDenom_split_and_inert {m r : ℕ} {q : ℝ}
    (hm : 2 ≤ m) (hmr : m ≤ r) (hq : 1 < q) :
    1 < localDoublingDenom m r q 1 ∧ localDoublingDenom 2 2 3 (-1) = 27 / 32 := by
  have hind : ∀ n, 2 ≤ n → n ≤ r → 1 < localDoublingDenom n r q 1 := by
    refine Nat.le_induction ?_ ?_
    · intro h2r
      unfold localDoublingDenom
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      have ha := splitEulerFactor_gt_one (k := r - 0) (by omega) hq
      have hb := splitEulerFactor_gt_one (k := r - 1) (by omega) hq
      nlinarith
    · intro n _hn ih hnr
      unfold localDoublingDenom at ih ⊢
      rw [Finset.prod_range_succ]
      have ha := ih (by omega)
      have hb := splitEulerFactor_gt_one (k := r - n) (by omega) hq
      nlinarith
  refine ⟨hind m hm hmr, ?_⟩
  unfold localDoublingDenom
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

/-- Inverse Euler polynomial `∏_{i < m} (1 - χ α_i q^{-σ})` of the local standard `L`-factor. -/
noncomputable def localStandardLInv (m : ℕ) (q σ : ℝ) (χ : ℂ) (α : Fin m → ℂ) : ℂ :=
  ∏ i : Fin m, (1 - χ * α i * ((q ^ (-σ) : ℝ) : ℂ))

/-- Unramified local standard `L`-factor value `L_v(σ, π_v, χ) = (localStandardLInv m q σ χ α)⁻¹`.
-/
noncomputable def localStandardLVal (m : ℕ) (q σ : ℝ) (χ : ℂ) (α : Fin m → ℂ) : ℂ :=
  (localStandardLInv m q σ χ α)⁻¹

/-- Nonvanishing of `localStandardLVal m q σ χ α` for `1 < q`, `0 < σ`, `‖χ‖ ≤ 1`, `‖α i‖ ≤ 1`. -/
theorem localStandardLVal_ne_zero {m : ℕ} {q σ : ℝ} {χ : ℂ} {α : Fin m → ℂ}
    (hq : 1 < q) (hσ : 0 < σ) (hχ : ‖χ‖ ≤ 1) (hα : ∀ i : Fin m, ‖α i‖ ≤ 1) :
    localStandardLVal m q σ χ α ≠ 0 := by
  unfold localStandardLVal localStandardLInv
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _hi
  have hq_pos : 0 < q ^ (-σ) := Real.rpow_pos_of_pos (lt_trans zero_lt_one hq) (-σ)
  have hq_lt : q ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hσ)
  have hprod_le : ‖χ * α i‖ ≤ 1 := by
    rw [norm_mul]
    linarith [mul_le_mul hχ (hα i) (norm_nonneg _) zero_le_one]
  have hterm_lt : ‖χ * α i * ((q ^ (-σ) : ℝ) : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hq_pos.le hprod_le) hq_lt
  intro hzero
  have hnorm_eq : (1 : ℝ) = ‖χ * α i * ((q ^ (-σ) : ℝ) : ℂ)‖ := by
    simpa only [norm_one] using congrArg norm (sub_eq_zero.mp hzero)
  linarith

section

variable {G H S : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Unnormalized Piatetski-Shapiro-Rallis local doubling zeta integral at `s₀ = (r - m) / 2`. -/
noncomputable def unnormalizedLocalDoubling
    (D : LocalThetaTriple G H S) (Lval rootPhase : ℂ) (denomVal : ℝ)
    (v₁ v₂ : H) (φ₁ φ₂ : S) : ℂ :=
  rootPhase * (Lval / (denomVal : ℂ)) * normalizedLocalDoubling D v₁ v₂ φ₁ φ₂

/-- Exact guarded Gan-Ichino comparison identity recovering `normalizedLocalDoubling` from
`unnormalizedLocalDoubling` whenever `Lval ≠ 0`, `denomVal ≠ 0`, and `‖rootPhase‖ = 1`. -/
theorem normalizedLocalDoubling_eq_calibrated
    (D : LocalThetaTriple G H S) {Lval rootPhase : ℂ} {denomVal : ℝ}
    (hL : Lval ≠ 0) (hdenom : denomVal ≠ 0) (hphase : ‖rootPhase‖ = 1)
    (v₁ v₂ : H) (φ₁ φ₂ : S) :
    normalizedLocalDoubling D v₁ v₂ φ₁ φ₂ =
      star rootPhase * ((denomVal : ℂ) / Lval) *
        unnormalizedLocalDoubling D Lval rootPhase denomVal v₁ v₂ φ₁ φ₂ := by
  have hdenomC : (denomVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom
  have hstar : star rootPhase * rootPhase = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hphase, one_pow,
      Complex.ofReal_one]
  have hfrac : ((denomVal : ℂ) / Lval) * (Lval / (denomVal : ℂ)) = 1 := by
    field_simp [hL, hdenomC]
  unfold unnormalizedLocalDoubling
  calc
    normalizedLocalDoubling D v₁ v₂ φ₁ φ₂
        = (star rootPhase * rootPhase) * (((denomVal : ℂ) / Lval) * (Lval / (denomVal : ℂ))) *
            normalizedLocalDoubling D v₁ v₂ φ₁ φ₂ := by rw [hstar, hfrac, mul_one, one_mul]
    _ = star rootPhase * ((denomVal : ℂ) / Lval) *
          (rootPhase * (Lval / (denomVal : ℂ)) * normalizedLocalDoubling D v₁ v₂ φ₁ φ₂) := by ring

/-- Unconditional Euler-calibrated Gan-Ichino local doubling identity at `s₀ = (r - m) / 2` for
any admissible local doubling triple `IsAdmissibleDoubling D` and tempered Satake parameters. -/
theorem normalizedLocalDoubling_eq_euler_calibrated
    (D : LocalThetaTriple G H S) (hadm : IsAdmissibleDoubling D)
    {η : ℝ} (hη : |η| ≤ 1) {χ rootPhase : ℂ} (hχ : ‖χ‖ ≤ 1) (hphase : ‖rootPhase‖ = 1)
    {α : Fin D.sourceDim → ℂ} (hα : ∀ i : Fin D.sourceDim, ‖α i‖ ≤ 1)
    (v₁ v₂ : H) (φ₁ φ₂ : S) :
    normalizedLocalDoubling D v₁ v₂ φ₁ φ₂ =
      star rootPhase * ((localDoublingDenom D.sourceDim D.targetDim D.resCard η : ℂ) /
        localStandardLVal D.sourceDim D.resCard
          (doublingCriticalPoint D.sourceDim D.targetDim + 1 / 2) χ α) *
        unnormalizedLocalDoubling D
          (localStandardLVal D.sourceDim D.resCard
            (doublingCriticalPoint D.sourceDim D.targetDim + 1 / 2) χ α) rootPhase
          (localDoublingDenom D.sourceDim D.targetDim D.resCard η) v₁ v₂ φ₁ φ₂ := by
  rcases hadm with ⟨hm, hmr, _heven, hq, _hscale⟩
  have hs0 : 0 ≤ doublingCriticalPoint D.sourceDim D.targetDim :=
    (doublingCriticalPoint_self_and_nonneg_iff D.sourceDim D.targetDim).2.mpr hmr
  exact normalizedLocalDoubling_eq_calibrated D
    (localStandardLVal_ne_zero hq (by linarith) hχ hα)
    (localDoublingDenom_ne_zero hm hmr hq hη) hphase v₁ v₂ φ₁ φ₂

/-- Vanishing of `liThetaInner` when the second source vector is zero. -/
@[scoped simp]
theorem liThetaInner_zero_right (D : LocalThetaTriple G H S) (v₁ : H) (φ₁ φ₂ : S) :
    liThetaInner D v₁ 0 φ₁ φ₂ = 0 := by
  unfold liThetaInner
  rw [map_zero, inner_zero_right]

/-- Vanishing of `normalizedLocalDoubling` when the second source vector is zero. -/
@[scoped simp]
theorem normalizedLocalDoubling_zero_right (D : LocalThetaTriple G H S) (v₁ : H) (φ₁ φ₂ : S) :
    normalizedLocalDoubling D v₁ 0 φ₁ φ₂ = 0 := by
  unfold normalizedLocalDoubling
  rw [liThetaInner_zero_right, mul_zero]

/-- Four-slot sesquilinearity of J.-S. Li's local theta inner product `liThetaInner`:
conjugate-linear in `v₁` and `φ₂`, and `ℂ`-linear in `v₂` and `φ₁`. -/
theorem liThetaInner_sesquilinear
    (D : LocalThetaTriple G H S) (c : ℂ) (v₁ v₂ : H) (φ₁ φ₂ : S) :
    liThetaInner D (c • v₁) v₂ φ₁ φ₂ = star c * liThetaInner D v₁ v₂ φ₁ φ₂ ∧
      liThetaInner D v₁ (c • v₂) φ₁ φ₂ = c * liThetaInner D v₁ v₂ φ₁ φ₂ ∧
      liThetaInner D v₁ v₂ (c • φ₁) φ₂ = c * liThetaInner D v₁ v₂ φ₁ φ₂ ∧
      liThetaInner D v₁ v₂ φ₁ (c • φ₂) = star c * liThetaInner D v₁ v₂ φ₁ φ₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold liThetaInner
    simp_rw [thetaIntertwiner_apply, LinearIsometryEquiv.map_smul, inner_smul_left,
      Complex.star_def, mul_smul, ← Finset.smul_sum]
    rw [smul_comm, inner_smul_right]
  · unfold liThetaInner
    rw [LinearMap.map_smul, inner_smul_right]
  · unfold liThetaInner
    simp_rw [thetaIntertwiner_apply, LinearIsometryEquiv.map_smul,
      smul_comm _ c, ← Finset.smul_sum]
    rw [smul_comm, inner_smul_right]
  · unfold liThetaInner
    rw [inner_smul_left, Complex.star_def]

/-- Hermitian conjugate symmetry `I_v(v₂, v₁, φ₂, φ₁) = star (I_v(v₁, v₂, φ₁, φ₂))`. -/
theorem liThetaInner_conj_symm
    (D : LocalThetaTriple G H S) (v₁ v₂ : H) (φ₁ φ₂ : S) :
    liThetaInner D v₂ v₁ φ₂ φ₁ = star (liThetaInner D v₁ v₂ φ₁ φ₂) := by
  unfold liThetaInner
  rw [thetaIntertwiner_apply, thetaIntertwiner_apply, inner_smul_right, inner_smul_right,
    inner_sum, inner_sum, Complex.star_def, map_mul, map_inv₀, RCLike.conj_natCast, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
  intro g
  simp only [Equiv.inv_apply, inner_smul_right, map_mul, inner_conj_symm]
  have hunit : inner ℂ (D.unitaryRep g v₂) v₁ = inner ℂ v₂ (D.unitaryRep g⁻¹ v₁) := by
    have hiso := (D.unitaryRep g⁻¹).inner_map_map (D.unitaryRep g v₂) v₁
    have hm := D.unitaryRep.map_mul g⁻¹ g
    rw [inv_mul_cancel, map_one] at hm
    have hact : D.unitaryRep g⁻¹ (D.unitaryRep g v₂) = v₂ :=
      LinearIsometryEquiv.congr_fun hm.symm v₂
    rw [hact] at hiso
    exact hiso.symm
  have hweil : inner ℂ φ₁ (D.weilRep g φ₂) = inner ℂ (D.weilRep g⁻¹ φ₁) φ₂ := by
    have hiso := (D.weilRep g⁻¹).inner_map_map φ₁ (D.weilRep g φ₂)
    have hm := D.weilRep.map_mul g⁻¹ g
    rw [inv_mul_cancel, map_one] at hm
    have hact : D.weilRep g⁻¹ (D.weilRep g φ₂) = φ₂ :=
      LinearIsometryEquiv.congr_fun hm.symm φ₂
    rw [hact] at hiso
    exact hiso.symm
  rw [hunit, hweil]

/-- Hermitian conjugate symmetry of `normalizedLocalDoubling`. -/
theorem normalizedLocalDoubling_conj_symm
    (D : LocalThetaTriple G H S) (v₁ v₂ : H) (φ₁ φ₂ : S) :
    normalizedLocalDoubling D v₂ v₁ φ₂ φ₁ = star (normalizedLocalDoubling D v₁ v₂ φ₁ φ₂) := by
  unfold normalizedLocalDoubling
  rw [liThetaInner_conj_symm, star_mul', Complex.star_def, Complex.conj_ofReal]

/-- Uniform matrix-coefficient Cauchy-Schwarz bound `‖I_v(v₁, v₂, φ₁, φ₂)‖ ≤ ‖v₁‖ ‖v₂‖ ‖φ₁‖ ‖φ₂‖`
for `liThetaInner`. -/
theorem norm_liThetaInner_le
    (D : LocalThetaTriple G H S) (v₁ v₂ : H) (φ₁ φ₂ : S) :
    ‖liThetaInner D v₁ v₂ φ₁ φ₂‖ ≤ ‖v₁‖ * ‖v₂‖ * ‖φ₁‖ * ‖φ₂‖ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ‖∑ g : G, inner ℂ (D.unitaryRep g v₁) v₂ • D.weilRep g φ₁‖ ≤
      (Fintype.card G : ℝ) * (‖v₁‖ * ‖v₂‖ * ‖φ₁‖) := by
    calc
      ‖∑ g : G, inner ℂ (D.unitaryRep g v₁) v₂ • D.weilRep g φ₁‖
          ≤ ∑ g : G, ‖inner ℂ (D.unitaryRep g v₁) v₂ • D.weilRep g φ₁‖ := norm_sum_le _ _
      _ ≤ ∑ _g : G, ‖v₁‖ * ‖v₂‖ * ‖φ₁‖ := by
        refine Finset.sum_le_sum ?_
        intro g _hg
        rw [norm_smul, LinearIsometryEquiv.norm_map]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg φ₁)
        simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (D.unitaryRep g v₁) v₂
      _ = (Fintype.card G : ℝ) * (‖v₁‖ * ‖v₂‖ * ‖φ₁‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hP : ‖thetaIntertwiner D v₁ φ₁ v₂‖ ≤ ‖v₁‖ * ‖v₂‖ * ‖φ₁‖ := by
    rw [thetaIntertwiner_apply, norm_smul, norm_inv, Complex.norm_natCast]
    calc
      (Fintype.card G : ℝ)⁻¹ * ‖∑ g : G, inner ℂ (D.unitaryRep g v₁) v₂ • D.weilRep g φ₁‖
          ≤ (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (‖v₁‖ * ‖v₂‖ * ‖φ₁‖)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
      _ = ‖v₁‖ * ‖v₂‖ * ‖φ₁‖ := inv_mul_cancel_left₀ hcard_pos.ne' _
  unfold liThetaInner
  calc
    ‖inner ℂ φ₂ (thetaIntertwiner D v₁ φ₁ v₂)‖
        ≤ ‖φ₂‖ * ‖thetaIntertwiner D v₁ φ₁ v₂‖ := norm_inner_le_norm _ _
    _ ≤ ‖φ₂‖ * (‖v₁‖ * ‖v₂‖ * ‖φ₁‖) := mul_le_mul_of_nonneg_left hP (norm_nonneg φ₂)
    _ = ‖v₁‖ * ‖v₂‖ * ‖φ₁‖ * ‖φ₂‖ := by ring

end

/-- Polarized Hilbert-Schmidt identity and intrinsic Cauchy-Schwarz inequality for `liThetaInner`
along any finite orthonormal basis `b` of `H`. -/
theorem liThetaInner_hilbertSchmidt_cauchy
    {G H S ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (b : OrthonormalBasis ι ℂ H) (D : LocalThetaTriple G H S)
    (v₁ v₂ : H) (φ₁ φ₂ : S) :
    liThetaInner D v₁ v₂ φ₁ φ₂ =
        ∑ i : ι, inner ℂ (thetaIntertwiner D v₂ φ₂ (b i)) (thetaIntertwiner D v₁ φ₁ (b i)) ∧
      ‖liThetaInner D v₁ v₂ φ₁ φ₂‖ ^ 2 ≤
        (liThetaInner D v₁ v₁ φ₁ φ₁).re * (liThetaInner D v₂ v₂ φ₂ φ₂).re := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpol : liThetaInner D v₁ v₂ φ₁ φ₂ =
      ∑ i : ι, inner ℂ (thetaIntertwiner D v₂ φ₂ (b i)) (thetaIntertwiner D v₁ φ₁ (b i)) := by
    have hexp : ∀ i : ι, inner ℂ (thetaIntertwiner D v₂ φ₂ (b i)) (thetaIntertwiner D v₁ φ₁ (b i)) =
        (Fintype.card G : ℂ)⁻¹ * ∑ g : G, inner ℂ (b i) (D.unitaryRep g v₂) *
          inner ℂ (D.weilRep g φ₂) (thetaIntertwiner D v₁ φ₁ (b i)) := by
      intro i
      conv_lhs =>
        rw [show inner ℂ (thetaIntertwiner D v₂ φ₂ (b i)) (thetaIntertwiner D v₁ φ₁ (b i)) =
          inner ℂ (((Fintype.card G : ℂ)⁻¹) •
            ∑ g : G, inner ℂ (D.unitaryRep g v₂) (b i) • D.weilRep g φ₂)
            (thetaIntertwiner D v₁ φ₁ (b i)) by rfl]
      rw [inner_smul_left, sum_inner]
      simp only [map_inv₀, RCLike.conj_natCast]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro g _hg
      rw [inner_smul_left, inner_conj_symm]
    simp_rw [hexp, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hg : ∀ g : G, ∑ i : ι, inner ℂ (b i) (D.unitaryRep g v₂) *
          inner ℂ (D.weilRep g φ₂) (thetaIntertwiner D v₁ φ₁ (b i)) =
        inner ℂ φ₂ (thetaIntertwiner D v₁ φ₁ v₂) := by
      intro g
      have hrepr : inner ℂ (D.weilRep g φ₂) (thetaIntertwiner D v₁ φ₁ (D.unitaryRep g v₂)) =
          ∑ i : ι, inner ℂ (b i) (D.unitaryRep g v₂) *
            inner ℂ (D.weilRep g φ₂) (thetaIntertwiner D v₁ φ₁ (b i)) := by
        conv_lhs => rw [← b.sum_repr' (D.unitaryRep g v₂)]
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [LinearMap.map_smul, inner_smul_right]
      rw [← hrepr, thetaIntertwiner_equivariant, LinearIsometryEquiv.inner_map_map]
    simp_rw [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]
    rfl
  refine ⟨hpol, ?_⟩
  rw [hpol, liThetaInner_self_eq_ofReal_sum b D v₁ φ₁, liThetaInner_self_eq_ofReal_sum b D v₂ φ₂,
    Complex.ofReal_re, Complex.ofReal_re]
  have hle : ‖∑ i : ι, inner ℂ (thetaIntertwiner D v₂ φ₂ (b i)) (thetaIntertwiner D v₁ φ₁ (b i))‖ ≤
      ∑ i : ι, ‖thetaIntertwiner D v₁ φ₁ (b i)‖ * ‖thetaIntertwiner D v₂ φ₂ (b i)‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
    intro i _hi
    rw [mul_comm]
    exact norm_inner_le_norm _ _
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hle 2)
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)

/-- Quantitative lower bound `‖T v‖⁴ ≤ (∑_i ‖T (b i)‖²) · Re I_v(v, v, T v, T v)` for any
`G`-equivariant linear map `T : H →ₗ[ℂ] S`. -/
theorem norm_apply_pow_four_le_liThetaInner_re
    {G H S ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (b : OrthonormalBasis ι ℂ H) (D : LocalThetaTriple G H S)
    (T : H →ₗ[ℂ] S) (hTeq : ∀ (g : G) (u : H), T (D.unitaryRep g u) = D.weilRep g (T u))
    (v : H) :
    ‖T v‖ ^ 4 ≤ (∑ i : ι, ‖T (b i)‖ ^ 2) * (liThetaInner D v v (T v) (T v)).re := by
  have hpair := sum_inner_apply_thetaIntertwiner b D T hTeq v
  have hnorm_sq : ‖T v‖ ^ 2 ≤ ∑ i : ι, ‖T (b i)‖ * ‖thetaIntertwiner D v (T v) (b i)‖ := by
    have hcast_norm : ‖(((‖T v‖ : ℝ) : ℂ) ^ 2)‖ = ‖T v‖ ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [← hcast_norm, ← hpair]
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun _i _hi ↦ norm_inner_le_norm _ _))
  rw [liThetaInner_self_eq_ofReal_sum b D v (T v), Complex.ofReal_re]
  calc
    ‖T v‖ ^ 4 = (‖T v‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ i : ι, ‖T (b i)‖ * ‖thetaIntertwiner D v (T v) (b i)‖) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hnorm_sq 2
    _ ≤ (∑ i : ι, ‖T (b i)‖ ^ 2) * (∑ i : ι, ‖thetaIntertwiner D v (T v) (b i)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

/-! ## Schur Orthogonality and Equal-Rank Gan–Ichino Formal Degrees -/

/-- Formal degree `d(π) = dim(π) / vol(G)` relative to Haar volume `volG > 0`. -/
noncomputable def formalDegree (volG : ℝ) (dimRep : ℕ) : ℝ := (dimRep : ℝ) / volG

/-- Strict positivity of `formalDegree volG dimRep` when `0 < volG` and `0 < dimRep`. -/
theorem formalDegree_pos {volG : ℝ} {dimRep : ℕ} (hvol : 0 < volG) (hdim : 0 < dimRep) :
    0 < formalDegree volG dimRep :=
  div_pos (Nat.cast_pos.mpr hdim) hvol

/-- Contragredient Haar-rescaling covariance `d_{c · μ}(π) = c⁻¹ · d_μ(π)` (`0 < c`, `0 < volG`). -/
theorem formalDegree_mul_vol {c volG : ℝ} (hc : 0 < c) (hvol : 0 < volG) (d : ℕ) :
    formalDegree (c * volG) d = c⁻¹ * formalDegree volG d := by
  have hc_ne : c ≠ 0 := hc.ne'
  have hvol_ne : volG ≠ 0 := hvol.ne'
  unfold formalDegree
  field_simp [hc_ne, hvol_ne]

/-- Schur orthogonality matrix-coefficient formula via `formalDegree` when `thetaIntertwiner D v φ`
acts on `H` by scalar multiplication `x ↦ c • x` with `D.weilRep = D.unitaryRep`. -/
theorem schur_orthogonality_of_scalar_intertwiner
    {G H ι : Type*} [Group G] [Fintype G] [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis ι ℂ H) (D : LocalThetaTriple G H H)
    (hrep : D.weilRep = D.unitaryRep) (v u φ w : H) {c : ℂ}
    (hscalar : ∀ x : H, thetaIntertwiner D v φ x = c • x) :
    liThetaInner D v u φ w =
      (((Fintype.card G : ℝ) * formalDegree (Fintype.card G : ℝ) (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
        inner ℂ v φ * inner ℂ w u := by
  have hcardG_C : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardG_R : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardI_C : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htrace : ∑ i : ι, inner ℂ (b i) (thetaIntertwiner D v φ (b i)) = inner ℂ v φ := by
    have hstep : ∀ i : ι, inner ℂ (b i) (thetaIntertwiner D v φ (b i)) = (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, inner ℂ (D.unitaryRep g v) (b i) * inner ℂ (b i) (D.unitaryRep g φ) := by
      intro i
      rw [thetaIntertwiner_apply, hrep, inner_smul_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro g _hg
      rw [inner_smul_right]
    simp_rw [hstep, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hg : ∀ g : G, ∑ i : ι, inner ℂ (D.unitaryRep g v) (b i) *
        inner ℂ (b i) (D.unitaryRep g φ) = inner ℂ v φ := by
      intro g
      rw [b.sum_inner_mul_inner, LinearIsometryEquiv.inner_map_map]
    simp_rw [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcardG_C]
  simp_rw [hscalar, inner_smul_right, b.inner_eq_one, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at htrace
  have hc : c = (Fintype.card ι : ℂ)⁻¹ * inner ℂ v φ := by
    rw [← htrace, inv_mul_cancel_left₀ hcardI_C]
  have hdeg : (Fintype.card G : ℝ) * formalDegree (Fintype.card G : ℝ) (Fintype.card ι) =
      (Fintype.card ι : ℝ) := mul_div_cancel₀ _ hcardG_R
  unfold liThetaInner
  rw [hscalar, inner_smul_right, hc, hdeg, Complex.ofReal_natCast, mul_assoc]

/-! ## Concrete Ground Producers and Sharpness Counterexamples -/

/-- Canonical coordinate orthonormal basis on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def euclideanOrthonormalBasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  OrthonormalBasis.ofRepr (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin n)))

/-- Unitary permutation representation `Equiv.Perm (Fin n) →* (ℂ^n ≃ₗᵢ[ℂ] ℂ^n)`. -/
noncomputable def permUnitaryHom (n : ℕ) :
    Equiv.Perm (Fin n) →* (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) where
  toFun g := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ g
  map_one' := LinearIsometryEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Coordinate action `(permUnitaryHom n g v) i = v (g⁻¹ i)`. -/
@[scoped simp]
theorem permUnitaryHom_apply_coord (n : ℕ) (g : Equiv.Perm (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (permUnitaryHom n g v) i = v (g⁻¹ i) := rfl

/-- For every `n ≥ 2`, `permUnitaryHom n` is a nontrivial unitary representation (`≠ 1`). -/
theorem permUnitaryHom_ne_one {n : ℕ} (hn : 2 ≤ n) : permUnitaryHom n ≠ 1 := by
  intro htriv
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ zero_ne_one (congrArg Fin.val h)
  have hmap := DFunLike.congr_fun htriv (Equiv.swap i0 i1)
  have heval := LinearIsometryEquiv.congr_fun hmap (EuclideanSpace.single i0 (1 : ℂ))
  have hcoord := congrArg (fun w : EuclideanSpace ℂ (Fin n) ↦ w i1) heval
  simp only [permUnitaryHom, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearIsometryEquiv.piLpCongrLeft_single, Equiv.swap_apply_left, MonoidHom.one_apply,
    LinearIsometryEquiv.coe_one, id_eq] at hcoord
  have h1 : (EuclideanSpace.single i1 (1 : ℂ) : EuclideanSpace ℂ (Fin n)) i1 = 1 := by simp
  have h0 : (EuclideanSpace.single i0 (1 : ℂ) : EuclideanSpace ℂ (Fin n)) i1 = 0 := by simp [hi01]
  rw [h1, h0] at hcoord
  exact one_ne_zero hcoord

/-- Closed ground producer #1 for `LocalThetaTriple`: equal-rank (`m = r = 2`, `s₀ = 0`) swap
theta triple on `Equiv.Perm (Fin 2)` over `ℂ²` at `q = 3` and `d_{2,v}(0) = 27 / 32`. -/
noncomputable def swapThetaTriple :
    LocalThetaTriple (Equiv.Perm (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
  ⟨2, 2, 3, permUnitaryHom 2, permUnitaryHom 2, localDoublingDenom 2 2 3 (-1)⟩

/-- Admissibility, nonvanishing theta lift, and strictly positive diagonal normalized doubling
value on `swapThetaTriple`. -/
theorem swapThetaTriple_admissible_and_pos :
    IsAdmissibleDoubling swapThetaTriple ∧
      HasNonzeroThetaLift swapThetaTriple ∧
      ∃ (v φ : EuclideanSpace ℂ (Fin 2)),
        0 < (normalizedLocalDoubling swapThetaTriple v v φ φ).re ∧
          (normalizedLocalDoubling swapThetaTriple v v φ φ).im = 0 := by
  have hscale : 0 < swapThetaTriple.plancherelScale := by
    change 0 < localDoublingDenom 2 2 3 (-1)
    rw [(localDoublingDenom_split_and_inert (m := 2) (r := 2) (q := 3)
      le_rfl le_rfl (by norm_num)).2]
    norm_num
  have hadm : IsAdmissibleDoubling swapThetaTriple :=
    ⟨le_rfl, le_rfl, ⟨0, rfl⟩, by norm_num [swapThetaTriple], hscale⟩
  have hlift : HasNonzeroThetaLift swapThetaTriple := by
    refine ⟨LinearMap.id, ?_, fun _g _u ↦ rfl⟩
    intro hzero
    have hcoord := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
      (LinearMap.congr_fun hzero (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)))
    simp at hcoord
  exact ⟨hadm, hlift, (hasNonzeroThetaLift_iff_re_pos
    (euclideanOrthonormalBasis 2) swapThetaTriple hscale).mp hlift⟩

/-- Standalone ground witness #1 (`m = r = 2, q = 3`) for `IsAdmissibleDoubling`. -/
theorem isAdmissibleDoubling_swapThetaTriple : IsAdmissibleDoubling swapThetaTriple :=
  swapThetaTriple_admissible_and_pos.1

/-- Group homomorphism embedding `Equiv.Perm (Fin 3)` into `Equiv.Perm (Fin 5)` via the first
summand of `@finSumFinEquiv 3 2 : Fin 3 ⊕ Fin 2 ≃ Fin 5`. -/
def liftPerm35Hom : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 5) where
  toFun g := (@finSumFinEquiv 3 2).permCongr (Equiv.sumCongr g (Equiv.refl (Fin 2)))
  map_one' := by
    ext i
    simp [Equiv.permCongr_apply]
  map_mul' g₁ g₂ := by
    ext i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    cases (@finSumFinEquiv 3 2).symm i with
    | inl j => rfl
    | inr k => rfl

/-- Unitary block-permutation representation of `Equiv.Perm (Fin 3)` on `EuclideanSpace ℂ (Fin 5)`.
-/
noncomputable def blockPermUnitaryHom35 :
    Equiv.Perm (Fin 3) →* (EuclideanSpace ℂ (Fin 5) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 5)) :=
  (permUnitaryHom 5).comp liftPerm35Hom

/-- Coordinate action `(blockPermUnitaryHom35 g v) i = v ((liftPerm35Hom g)⁻¹ i)`. -/
@[scoped simp]
theorem blockPermUnitaryHom35_apply_coord (g : Equiv.Perm (Fin 3))
    (v : EuclideanSpace ℂ (Fin 5)) (i : Fin 5) :
    (blockPermUnitaryHom35 g v) i = v ((liftPerm35Hom g)⁻¹ i) := rfl

/-- Nontriviality of `blockPermUnitaryHom35` (`≠ 1`) on `Equiv.Perm (Fin 3)`. -/
theorem blockPermUnitaryHom35_ne_one : blockPermUnitaryHom35 ≠ 1 := by
  intro htriv
  let i0 : Fin 5 := @finSumFinEquiv 3 2 (Sum.inl 0)
  let i1 : Fin 5 := @finSumFinEquiv 3 2 (Sum.inl 1)
  have hi01 : i0 ≠ i1 := fun heq ↦ by cases (@finSumFinEquiv 3 2).injective heq
  have hact : liftPerm35Hom (Equiv.swap (0 : Fin 3) 1) i0 = i1 := by
    unfold liftPerm35Hom
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply, i0, i1,
      Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.swap_apply_left]
  have hmap := DFunLike.congr_fun htriv (Equiv.swap (0 : Fin 3) 1)
  have heval := LinearIsometryEquiv.congr_fun hmap (EuclideanSpace.single i0 (1 : ℂ))
  have hcoord := congrArg (fun w : EuclideanSpace ℂ (Fin 5) ↦ w i1) heval
  simp only [blockPermUnitaryHom35, MonoidHom.coe_comp, Function.comp_apply, permUnitaryHom,
    MonoidHom.coe_mk, OneHom.coe_mk, LinearIsometryEquiv.piLpCongrLeft_single, hact,
    MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq] at hcoord
  have h1 : (EuclideanSpace.single i1 (1 : ℂ) : EuclideanSpace ℂ (Fin 5)) i1 = 1 := by simp
  have h0 : (EuclideanSpace.single i0 (1 : ℂ) : EuclideanSpace ℂ (Fin 5)) i1 = 0 := by simp [hi01]
  rw [h1, h0] at hcoord
  exact one_ne_zero hcoord

/-- Nontriviality of `liftPerm35Hom` (`≠ 1`) on `Equiv.Perm (Fin 3)`. -/
theorem liftPerm35Hom_ne_one : liftPerm35Hom ≠ 1 := fun htriv ↦
  blockPermUnitaryHom35_ne_one (by rw [blockPermUnitaryHom35, htriv, MonoidHom.comp_one])

/-- Closed ground producer #2 for `LocalThetaTriple`: unequal-rank (`m = 3, r = 5, s₀ = 1`)
same-parity `S_3`-equivariant theta triple over `ℂ³` and `ℂ⁵` at `q = 5`. -/
noncomputable def trialityThetaTriple :
    LocalThetaTriple (Equiv.Perm (Fin 3))
      (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 5)) :=
  ⟨3, 5, 5, permUnitaryHom 3, blockPermUnitaryHom35, localDoublingDenom 3 5 5 1⟩

/-- Admissibility (`s₀ = 1`), explicit `S_3`-equivariant theta lift `ℂ³ →ₗ[ℂ] ℂ⁵`, and strictly
positive normalized diagonal doubling value on `trialityThetaTriple`. -/
theorem trialityThetaTriple_admissible_and_pos :
    IsAdmissibleDoubling trialityThetaTriple ∧
      HasNonzeroThetaLift trialityThetaTriple ∧
      ∃ (v : EuclideanSpace ℂ (Fin 3)) (φ : EuclideanSpace ℂ (Fin 5)),
        0 < (normalizedLocalDoubling trialityThetaTriple v v φ φ).re ∧
          (normalizedLocalDoubling trialityThetaTriple v v φ φ).im = 0 := by
  have hscale : 0 < trialityThetaTriple.plancherelScale :=
    localDoublingDenom_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hadm : IsAdmissibleDoubling trialityThetaTriple :=
    ⟨by norm_num [trialityThetaTriple], by norm_num [trialityThetaTriple],
      ⟨1, rfl⟩, by norm_num [trialityThetaTriple], hscale⟩
  let emb : Fin 3 → Fin 5 := fun j ↦ @finSumFinEquiv 3 2 (Sum.inl j)
  let T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 5) :=
    { toFun := fun u ↦ ∑ j : Fin 3, u j • EuclideanSpace.single (emb j) (1 : ℂ)
      map_add' := fun u₁ u₂ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum] }
  have hlift : HasNonzeroThetaLift trialityThetaTriple := by
    refine ⟨T, ?_, ?_⟩
    · intro hzero
      have hvec : T (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) =
          EuclideanSpace.single (emb 0) (1 : ℂ) := by
        change (∑ j : Fin 3,
          (EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : EuclideanSpace ℂ (Fin 3)) j •
            EuclideanSpace.single (emb j) (1 : ℂ)) = _
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _hj hj0
          have h0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : EuclideanSpace ℂ (Fin 3)) j =
              0 := by simp [hj0]
          rw [h0, zero_smul]
        · exact fun hmem ↦ absurd (Finset.mem_univ 0) hmem
      have h0vec := LinearMap.congr_fun hzero (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
      rw [hvec, LinearMap.zero_apply] at h0vec
      have hcoord := congrArg (fun w : EuclideanSpace ℂ (Fin 5) ↦ w (emb 0)) h0vec
      simp at hcoord
    · intro g u
      simp only [T, trialityThetaTriple, blockPermUnitaryHom35, MonoidHom.coe_comp,
        Function.comp_apply, permUnitaryHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, map_sum, LinearIsometryEquiv.map_smul,
        LinearIsometryEquiv.piLpCongrLeft_single]
      have hlift_emb : ∀ j : Fin 3, liftPerm35Hom g (emb j) = emb (g j) := fun j ↦ by
        unfold liftPerm35Hom
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply, emb,
          Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
      simp_rw [hlift_emb]
      refine (Fintype.sum_equiv g _ _ ?_).symm
      intro k
      simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  exact ⟨hadm, hlift, (hasNonzeroThetaLift_iff_re_pos
    (euclideanOrthonormalBasis 3) trialityThetaTriple hscale).mp hlift⟩

/-- Standalone ground witness #2 (`m = 3, r = 5, q = 5`) for `IsAdmissibleDoubling`. -/
theorem isAdmissibleDoubling_trialityThetaTriple : IsAdmissibleDoubling trialityThetaTriple :=
  trialityThetaTriple_admissible_and_pos.1

/-- Pairwise distinctness of all scalar fields between `swapThetaTriple` and
`trialityThetaTriple`. -/
theorem swapThetaTriple_scalars_ne_triality :
    swapThetaTriple.sourceDim ≠ trialityThetaTriple.sourceDim ∧
      swapThetaTriple.targetDim ≠ trialityThetaTriple.targetDim ∧
      swapThetaTriple.resCard ≠ trialityThetaTriple.resCard ∧
      swapThetaTriple.plancherelScale ≠ trialityThetaTriple.plancherelScale := by
  have h1 : swapThetaTriple.plancherelScale = 27 / 32 :=
    (localDoublingDenom_split_and_inert (m := 2) (r := 2) (q := 3) le_rfl le_rfl (by norm_num)).2
  have h2 : 1 < trialityThetaTriple.plancherelScale :=
    (localDoublingDenom_split_and_inert (m := 3) (r := 5) (q := 5)
      (by norm_num) (by norm_num) (by norm_num)).1
  exact ⟨by norm_num [swapThetaTriple, trialityThetaTriple],
    by norm_num [swapThetaTriple, trialityThetaTriple],
    by norm_num [swapThetaTriple, trialityThetaTriple], by linarith⟩

/-- Sign unitary representation of `Equiv.Perm (Fin 2)` on `EuclideanSpace ℂ (Fin 2)` acting by
`g ↦ (Equiv.Perm.sign g : ℤ) • id`. -/
noncomputable def signScalarUnitaryHom :
    Equiv.Perm (Fin 2) →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun g :=
    { toFun := fun v ↦ (Equiv.Perm.sign g : ℤ) • v
      invFun := fun v ↦ (Equiv.Perm.sign g : ℤ) • v
      left_inv := fun v ↦ by
        rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs
        · simp [hs]
        · simp [hs]
      right_inv := fun v ↦ by
        rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs
        · simp [hs]
        · simp [hs]
      map_add' := fun u v ↦ zsmul_add _ _ _
      map_smul' := fun c v ↦ smul_comm _ c v
      norm_map' := fun v ↦ by
        rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs
        · simp [hs]
        · simp [hs] }
  map_one' := LinearIsometryEquiv.ext fun _ ↦ by simp
  map_mul' _ _ := LinearIsometryEquiv.ext fun _ ↦ by simp [mul_smul]

/-- Nontriviality of `signScalarUnitaryHom` (`≠ 1`) on `Equiv.Perm (Fin 2)`. -/
theorem signScalarUnitaryHom_ne_one : signScalarUnitaryHom ≠ 1 := by
  intro htriv
  have h1 := LinearIsometryEquiv.congr_fun
    (DFunLike.congr_fun htriv (Equiv.swap (0 : Fin 2) 1))
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  have hcoord := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h1
  have hswap : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    Equiv.Perm.sign_swap Fin.zero_ne_one
  simp [signScalarUnitaryHom, hswap] at hcoord
  norm_num at hcoord

/-- Sharpness counterexample for Gan-Ichino local positivity (`θ_{W_v}(π_v) = 0`). -/
noncomputable def signTwistedThetaTriple :
    LocalThetaTriple (Equiv.Perm (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
  ⟨2, 2, 7, signScalarUnitaryHom, 1, 1⟩

/-- Sharpness theorem: `signTwistedThetaTriple` satisfies `IsAdmissibleDoubling`, yet
`¬ HasNonzeroThetaLift signTwistedThetaTriple` and `normalizedLocalDoubling` vanishes identically
for all vectors `v, φ`, proving that `HasNonzeroThetaLift` is indispensable for positivity. -/
theorem sharpness_signTwistedThetaTriple :
    IsAdmissibleDoubling signTwistedThetaTriple ∧
      ¬ HasNonzeroThetaLift signTwistedThetaTriple ∧
      ∀ v φ : EuclideanSpace ℂ (Fin 2),
        normalizedLocalDoubling signTwistedThetaTriple v v φ φ = 0 := by
  have heq_zero : ∀ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      (∀ (g : Equiv.Perm (Fin 2)) (u : EuclideanSpace ℂ (Fin 2)),
        T (signTwistedThetaTriple.unitaryRep g u) = signTwistedThetaTriple.weilRep g (T u)) →
      T = 0 := by
    intro T hTeq
    ext u i
    have hswap := hTeq (Equiv.swap (0 : Fin 2) 1) u
    have hneg : signTwistedThetaTriple.unitaryRep (Equiv.swap (0 : Fin 2) 1) u = -u := by
      change (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) • u = -u
      rw [Equiv.Perm.sign_swap Fin.zero_ne_one]
      simp
    have htriv : signTwistedThetaTriple.weilRep (Equiv.swap (0 : Fin 2) 1) (T u) = T u := rfl
    rw [hneg, map_neg, htriv] at hswap
    have hcoord := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w i) hswap
    simp only [PiLp.neg_apply, LinearMap.zero_apply, PiLp.zero_apply] at hcoord ⊢
    have htwo : (2 : ℂ) * (T u) i = 0 := by linear_combination -hcoord
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  refine ⟨⟨le_rfl, le_rfl, ⟨0, rfl⟩, by norm_num [signTwistedThetaTriple], zero_lt_one⟩, ?_, ?_⟩
  · rintro ⟨T, hTne, hTeq⟩
    exact hTne (heq_zero T hTeq)
  · intro v φ
    have hPzero := heq_zero (thetaIntertwiner signTwistedThetaTriple v φ)
      (thetaIntertwiner_equivariant signTwistedThetaTriple v φ)
    unfold normalizedLocalDoubling liThetaInner
    rw [hPzero, LinearMap.zero_apply, inner_zero_right, mul_zero]

end NumberTheory.Automorphic.DoublingPlancherelScalar
