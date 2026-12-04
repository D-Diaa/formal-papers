module

public import PaperLib.NumericalAnalysis.OptimalRecovery.ChebyshevCenter

/-!
# Real Chebyshev Eccentricity Bridges, `RCLike` Uniqueness, and Symmetric Witnesses

Complementary optimal-recovery API on the canonical Chebyshev-center carriers
(`NumericalAnalysis.OptimalRecovery.chebyshevEccentricity`,
`NumericalAnalysis.OptimalRecovery.chebyshevRadius`,
`NumericalAnalysis.OptimalRecovery.IsChebyshevCenter`):

- **Real eccentricity and `sSup` bridges**:
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_toReal_eq_sSup_dist`,
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_toReal_eq_sSup_norm_sub`,
  `NumericalAnalysis.OptimalRecovery.dist_le_chebyshevEccentricity_toReal`,
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_toReal_le_iff`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_iff_forall_toReal_le`.
- **Complex and real (`RCLike 𝕜`) inner-product uniqueness**:
  `NumericalAnalysis.OptimalRecovery.IsChebyshevCenter.eq_of_isBounded_of_rclike`.
- **Symmetric-witness Chebyshev center criteria**:
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_of_exists_symmetric_witness_of_rclike`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_of_exists_symmetric_witness`.
- **Concrete witnesses and sharpness**:
  `NumericalAnalysis.OptimalRecovery.chebyshevCenter_complexFin2_symmetric`,
  `NumericalAnalysis.OptimalRecovery.chebyshevCenter_piFin2_supNorm_nonunique`.
-/

public section

open scoped ENNReal

namespace NumericalAnalysis.OptimalRecovery

/-! ### Real Eccentricity and `sSup` Bridges -/

section PseudoMetricSpace

variable {Y : Type*} [PseudoMetricSpace Y]

/-- For a nonempty bounded subset `A` of a pseudometric space `Y` and `g : Y`, the real
Chebyshev eccentricity `(chebyshevEccentricity A g).toReal` equals the real supremum
`sSup ((fun x ↦ dist x g) '' A)`. -/
theorem chebyshevEccentricity_toReal_eq_sSup_dist {A : Set Y} (hAne : A.Nonempty)
    (hbdd : Bornology.IsBounded A) (g : Y) :
    (chebyshevEccentricity A g).toReal = sSup ((fun x ↦ dist x g) '' A) := by
  have htop : chebyshevEccentricity A g ≠ ⊤ :=
    (chebyshevEccentricity_lt_top_of_isBounded hbdd g).ne
  have hS_ne : ((fun x ↦ dist x g) '' A).Nonempty := hAne.image _
  have hS_bdd : BddAbove ((fun x ↦ dist x g) '' A) := by
    refine ⟨(chebyshevEccentricity A g).toReal, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [dist_comm, dist_edist]
    exact ENNReal.toReal_mono htop (edist_le_chebyshevEccentricity hx g)
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ by
    dsimp only
    rw [dist_comm, dist_edist]
    exact ENNReal.toReal_mono htop (edist_le_chebyshevEccentricity hx g))
  obtain ⟨a₀, ha₀⟩ := hAne
  have hS_nonneg : 0 ≤ sSup ((fun x ↦ dist x g) '' A) :=
    dist_nonneg.trans (le_csSup hS_bdd ⟨a₀, ha₀, rfl⟩)
  have hecc_le : chebyshevEccentricity A g ≤ ENNReal.ofReal (sSup ((fun x ↦ dist x g) '' A)) := by
    refine iSup₂_le fun a ha ↦ ?_
    rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal (le_csSup hS_bdd ⟨a, ha, rfl⟩)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hecc_le).trans_eq
    (ENNReal.toReal_ofReal hS_nonneg)

/-- Every point `a ∈ A` of a bounded set `A` satisfies
`dist y a ≤ (chebyshevEccentricity A y).toReal`. -/
theorem dist_le_chebyshevEccentricity_toReal {A : Set Y} (hbdd : Bornology.IsBounded A)
    {a : Y} (ha : a ∈ A) (y : Y) :
    dist y a ≤ (chebyshevEccentricity A y).toReal := by
  rw [dist_edist]
  exact ENNReal.toReal_mono (chebyshevEccentricity_lt_top_of_isBounded hbdd y).ne
    (edist_le_chebyshevEccentricity ha y)

/-- For a bounded set `A` and `0 ≤ r`, `(chebyshevEccentricity A y).toReal ≤ r` if and only if
`dist y a ≤ r` for every `a ∈ A`. -/
theorem chebyshevEccentricity_toReal_le_iff {A : Set Y} (hbdd : Bornology.IsBounded A)
    {y : Y} {r : ℝ} (hr : 0 ≤ r) :
    (chebyshevEccentricity A y).toReal ≤ r ↔ ∀ a ∈ A, dist y a ≤ r := by
  refine ⟨fun h a ha ↦ (dist_le_chebyshevEccentricity_toReal hbdd ha y).trans h, fun h ↦ ?_⟩
  have hecc : chebyshevEccentricity A y ≤ ENNReal.ofReal r := by
    refine iSup₂_le fun a ha ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h a ha)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hecc).trans_eq (ENNReal.toReal_ofReal hr)

/-- For a bounded subset `A` of a pseudometric space `Y`, `g : Y` is a Chebyshev center of `A` if
and only if `(chebyshevEccentricity A g).toReal ≤ (chebyshevEccentricity A h).toReal` for all
`h : Y`. -/
theorem isChebyshevCenter_iff_forall_toReal_le {A : Set Y} (hbdd : Bornology.IsBounded A)
    {g : Y} :
    IsChebyshevCenter A g ↔
      ∀ h : Y, (chebyshevEccentricity A g).toReal ≤ (chebyshevEccentricity A h).toReal := by
  rw [isChebyshevCenter_iff_forall_le]
  refine forall_congr' fun h ↦ ?_
  exact (ENNReal.toReal_le_toReal (chebyshevEccentricity_lt_top_of_isBounded hbdd g).ne
    (chebyshevEccentricity_lt_top_of_isBounded hbdd h).ne).symm

end PseudoMetricSpace

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- For a nonempty bounded subset `A` of a seminormed additive group `E` and `g : E`, the real
Chebyshev eccentricity `(chebyshevEccentricity A g).toReal` equals
`sSup ((fun x ↦ ‖x - g‖) '' A)`. -/
theorem chebyshevEccentricity_toReal_eq_sSup_norm_sub {A : Set E} (hAne : A.Nonempty)
    (hbdd : Bornology.IsBounded A) (g : E) :
    (chebyshevEccentricity A g).toReal = sSup ((fun x ↦ ‖x - g‖) '' A) := by
  simpa only [dist_eq_norm] using chebyshevEccentricity_toReal_eq_sSup_dist hAne hbdd g

end SeminormedAddCommGroup

/-! ### `RCLike` Inner-Product Uniqueness and Symmetric-Witness Criteria -/

section InnerProductUniqueness

/-- **Garkavi uniqueness in `RCLike 𝕜` inner product spaces**: every nonempty bounded subset `A` of
a real or complex inner product space admits at most one Chebyshev center. -/
theorem IsChebyshevCenter.eq_of_isBounded_of_rclike {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {A : Set E} (hAne : A.Nonempty)
    (hbdd : Bornology.IsBounded A) {c₁ c₂ : E} (hc₁ : IsChebyshevCenter A c₁)
    (hc₂ : IsChebyshevCenter A c₂) : c₁ = c₂ := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  exact hc₁.eq_of_isBounded hAne hbdd hc₂

end InnerProductUniqueness

section SymmetricWitness

/-- **Symmetric-witness criterion over `RCLike 𝕜`**: if `g + h₀ ∈ A`, `g - h₀ ∈ A`, and
`∀ x ∈ A, ‖x - g‖ ≤ ‖h₀‖`, then `g` is a Chebyshev center of `A` with both `chebyshevRadius A`
and `(chebyshevEccentricity A g).toReal` equal to `‖h₀‖`. -/
theorem isChebyshevCenter_of_exists_symmetric_witness_of_rclike {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {A : Set E} {g h₀ : E}
    (hplus : g + h₀ ∈ A) (hminus : g - h₀ ∈ A) (hbound : ∀ x ∈ A, ‖x - g‖ ≤ ‖h₀‖) :
    IsChebyshevCenter A g ∧ chebyshevRadius A = ‖h₀‖ ∧
      (chebyshevEccentricity A g).toReal = ‖h₀‖ := by
  have hbdd : Bornology.IsBounded A := by
    refine Metric.isBounded_iff.mpr ⟨2 * ‖h₀‖, fun x hx y hy ↦ ?_⟩
    calc dist x y = ‖(x - g) - (y - g)‖ := by rw [dist_eq_norm, sub_sub_sub_cancel_right]
      _ ≤ ‖x - g‖ + ‖y - g‖ := norm_sub_le _ _
      _ ≤ ‖h₀‖ + ‖h₀‖ := add_le_add (hbound x hx) (hbound y hy)
      _ = 2 * ‖h₀‖ := (two_mul _).symm
  have hecc_g : (chebyshevEccentricity A g).toReal = ‖h₀‖ := by
    refine le_antisymm ((chebyshevEccentricity_toReal_le_iff hbdd (norm_nonneg h₀)).mpr
      fun x hx ↦ by rw [dist_eq_norm, norm_sub_rev]; exact hbound x hx) ?_
    have hle := dist_le_chebyshevEccentricity_toReal hbdd hplus g
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg] at hle
    exact hle
  have hcenter : IsChebyshevCenter A g := by
    refine (isChebyshevCenter_iff_forall_toReal_le hbdd).mpr fun y ↦ ?_
    rw [hecc_g]
    have h1 := dist_le_chebyshevEccentricity_toReal hbdd hplus y
    have h2 := dist_le_chebyshevEccentricity_toReal hbdd hminus y
    have h2norm : 2 * ‖h₀‖ = ‖(g + h₀) - (g - h₀)‖ := by
      rw [show (g + h₀) - (g - h₀) = (2 : 𝕜) • h₀ by rw [two_smul]; abel, norm_smul,
        show ‖(2 : 𝕜)‖ = 2 by norm_num]
    have htri : ‖(g + h₀) - (g - h₀)‖ ≤ dist y (g + h₀) + dist y (g - h₀) := by
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y (g + h₀)]
      calc ‖(g + h₀) - (g - h₀)‖ = ‖((g + h₀) - y) + (y - (g - h₀))‖ := by abel_nf
        _ ≤ ‖(g + h₀) - y‖ + ‖y - (g - h₀)‖ := norm_add_le _ _
    linarith
  have hrad : chebyshevRadius A = ‖h₀‖ := by
    rw [chebyshevRadius_def, ← hcenter, hecc_g]
  exact ⟨hcenter, hrad, hecc_g⟩

/-- **Symmetric-witness criterion in real seminormed spaces**: if `g + h₀ ∈ A`, `g - h₀ ∈ A`, and
`∀ x ∈ A, ‖x - g‖ ≤ ‖h₀‖`, then `g` is a Chebyshev center of `A` with both `chebyshevRadius A`
and `(chebyshevEccentricity A g).toReal` equal to `‖h₀‖`. -/
theorem isChebyshevCenter_of_exists_symmetric_witness {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} {g h₀ : E} (hplus : g + h₀ ∈ A) (hminus : g - h₀ ∈ A)
    (hbound : ∀ x ∈ A, ‖x - g‖ ≤ ‖h₀‖) :
    IsChebyshevCenter A g ∧ chebyshevRadius A = ‖h₀‖ ∧
      (chebyshevEccentricity A g).toReal = ‖h₀‖ :=
  isChebyshevCenter_of_exists_symmetric_witness_of_rclike (𝕜 := ℝ) hplus hminus hbound

end SymmetricWitness

/-! ### Concrete Complex Witness and $\ell^\infty$ Non-Uniqueness Sharpness -/

section Witnesses

/-- Complex symmetric-witness example on `EuclideanSpace ℂ (Fin 2)`: for `g = !₂[1, Complex.I]`
and `h₀ = !₂[Complex.I, 1]`, the three-point set `{g + h₀, g - h₀, g}` has Chebyshev radius
`Real.sqrt 2` and unique Chebyshev center `g`. -/
theorem chebyshevCenter_complexFin2_symmetric :
    let g : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
    let h₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![Complex.I, 1]
    let A : Set (EuclideanSpace ℂ (Fin 2)) := {g + h₀, g - h₀, g}
    IsChebyshevCenter A g ∧ chebyshevRadius A = Real.sqrt 2 ∧
      ∀ y : EuclideanSpace ℂ (Fin 2), IsChebyshevCenter A y ↔ y = g := by
  intro g h₀ A
  have hplus : g + h₀ ∈ A := Set.mem_insert _ _
  have hminus : g - h₀ ∈ A := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hbound : ∀ x ∈ A, ‖x - g‖ ≤ ‖h₀‖ := by
    rintro x (rfl | rfl | rfl)
    · rw [add_sub_cancel_left]
    · rw [sub_sub_cancel_left, norm_neg]
    · rw [sub_self, norm_zero]
      exact norm_nonneg _
  obtain ⟨hcenter, hrad, _⟩ :=
    isChebyshevCenter_of_exists_symmetric_witness_of_rclike (𝕜 := ℂ) hplus hminus hbound
  have hh₀ : ‖h₀‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    simp [h₀]
    norm_num
  have hne : A.Nonempty := ⟨_, hplus⟩
  have hbdd : Bornology.IsBounded A := (Set.toFinite A).isCompact.isBounded
  refine ⟨hcenter, hrad.trans hh₀, fun y ↦
    ⟨fun hy ↦ hy.eq_of_isBounded_of_rclike (𝕜 := ℂ) hne hbdd hcenter, fun hy ↦ hy ▸ hcenter⟩⟩

/-- Non-uniqueness sharpness witness in the `ℓ^∞` normed space `Fin 2 → ℝ`: for the symmetric
two-point set `A = {![1, 0], ![-1, 0]}`, both `![0, 0]` and `![0, 1]` are distinct Chebyshev
centers of `A` with `chebyshevRadius A = 1`, demonstrating that inner-product structure is
essential for Chebyshev center uniqueness. -/
theorem chebyshevCenter_piFin2_supNorm_nonunique :
    let p₁ : Fin 2 → ℝ := ![1, 0]
    let p₂ : Fin 2 → ℝ := ![-1, 0]
    let c₁ : Fin 2 → ℝ := ![0, 0]
    let c₂ : Fin 2 → ℝ := ![0, 1]
    let A : Set (Fin 2 → ℝ) := {p₁, p₂}
    IsChebyshevCenter A c₁ ∧ IsChebyshevCenter A c₂ ∧ c₁ ≠ c₂ ∧ chebyshevRadius A = 1 := by
  intro p₁ p₂ c₁ c₂ A
  have hp₁_mem : c₁ + p₁ ∈ A := by
    rw [show c₁ + p₁ = p₁ by ext i; fin_cases i <;> simp [c₁, p₁]]
    exact Set.mem_insert p₁ _
  have hp₂_mem : c₁ - p₁ ∈ A := by
    rw [show c₁ - p₁ = p₂ by ext i; fin_cases i <;> simp [c₁, p₁, p₂]]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton p₂)
  have hp₁_norm : ‖p₁‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [p₁]
    · simpa [p₁] using norm_le_pi_norm p₁ 0
  have hbound : ∀ x ∈ A, ‖x - c₁‖ ≤ ‖p₁‖ := by
    rintro x (rfl | rfl)
    · rw [show p₁ - c₁ = p₁ by ext i; fin_cases i <;> simp [c₁, p₁]]
    · rw [show p₂ - c₁ = -p₁ by ext i; fin_cases i <;> simp [c₁, p₁, p₂], norm_neg]
  obtain ⟨hc₁, hrad, _⟩ :=
    isChebyshevCenter_of_exists_symmetric_witness hp₁_mem hp₂_mem hbound
  have hrad1 : chebyshevRadius A = 1 := hrad.trans hp₁_norm
  have hbdd : Bornology.IsBounded A := (Set.toFinite A).isCompact.isBounded
  have hc₂ : IsChebyshevCenter A c₂ := by
    rw [isChebyshevCenter_iff_real hbdd, hrad1]
    rintro x (rfl | rfl) <;> rw [dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one] <;>
      intro i <;> fin_cases i <;> norm_num [c₂, p₁, p₂]
  have hne : c₁ ≠ c₂ := fun h ↦ by
    have h1 := congrArg (· 1) h
    norm_num [c₁, c₂] at h1
  exact ⟨hc₁, hc₂, hne, hrad1⟩

end Witnesses

end NumericalAnalysis.OptimalRecovery
