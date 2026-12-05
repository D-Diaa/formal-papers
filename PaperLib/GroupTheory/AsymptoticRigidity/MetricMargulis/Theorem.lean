module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup
public import PaperLib.GroupTheory.AsymptoticRigidity.MetricMargulis.Packing

/-!
# Bounded-Scale Growth and the Generalized Metric Margulis Theorem

The Breuillard–Green–Tao bounded-scale relative growth criterion, subgroup inheritance of
finite-index step-$s$ nilpotency, the reduction under standard Lean axioms from virtually
nilpotent envelopes to the
generalized metric Margulis lemma, unconditional consequences under standard Lean axioms, and
(under standard Lean axioms) base-case
witness and hypothesis-sharpness counterexamples in arbitrary pseudometric and metric spaces.

## Main declarations

* `Group.BreuillardGreenTaoBoundedScaleGrowth`,
  `Group.exists_nilpotent_of_bounded_growth_of_virtualNilpotentEnvelope`,
  `Group.breuillardGreenTaoBoundedScaleGrowth_of_virtualNilpotentEnvelope`,
  `Group.exists_finiteIndex_isNilpotentOfStep_subgroup`, `Group.isVirtuallyNilpotent_subgroup`,
  `Group.isVirtuallyNilpotent_of_breuillardGreenTaoBoundedScaleGrowth`.
* `Metric.BreuillardGreenTaoMetricMargulis`,
  `Metric.isVirtuallyNilpotent_almostStabilizer_of_breuillardGreenTaoMetricMargulis`,
  `Metric.isVirtuallyNilpotent_of_breuillardGreenTaoMetricMargulis_of_closure`,
  `Metric.exists_almostStabilizer_nilpotent_of_hasUniformSmallScalePacking`,
  `Metric.exists_almostStabilizer_nilpotent_of_virtualNilpotentEnvelope`,
  `Metric.breuillardGreenTaoMetricMargulis_of_virtualNilpotentEnvelope`.
* `Group.breuillardGreenTaoBoundedScaleGrowth`, `Metric.breuillardGreenTaoMetricMargulis`,
  `Metric.isVirtuallyNilpotent_almostStabilizer_of_hasBoundedFourOnePacking`,
  `Metric.isVirtuallyNilpotent_of_small_displacement_generators`,
  `Metric.exists_almostStabilizer_nilpotent_of_uniformSmallScalePacking`: unconditional (Lean with
  standard axioms) bounded-scale growth and generalized metric Margulis theorems.
* `Metric.exists_almostStabilizer_nilpotent_int_real`,
  `Metric.not_isVirtuallyNilpotent_almostStabilizer_of_not_proper_freeGroup_fin_two`,
  `Metric.exists_metricallyProper_isometric_not_virtuallyNilpotent_almostStabilizer`: proved under
  standard Lean axioms, base-case witness and hypothesis-sharpness counterexamples.
-/

@[expose] public section

open Set
open scoped Pointwise

private lemma image_coe_preimage_closure {G : Type*} [Group G] (S : Set G) :
    (Subtype.val : Subgroup.closure S → G) '' ((Subtype.val : Subgroup.closure S → G) ⁻¹' S) = S :=
  Set.ext fun g ↦ ⟨fun ⟨_, hu, hgu⟩ ↦ hgu ▸ hu, fun hg ↦ ⟨⟨g, Subgroup.subset_closure hg⟩, hg, rfl⟩⟩

private lemma isFiniteSymmGenSet_preimage_closure {G : Type*} [Group G] {S : Set G}
    (hfin : S.Finite) (h1 : (1 : G) ∈ S) (hinv : S⁻¹ = S) :
    Group.IsFiniteSymmGenSet ((Subtype.val : Subgroup.closure S → G) ⁻¹' S) := by
  set H := Subgroup.closure S; set S₀ : Set H := (Subtype.val : H → G) ⁻¹' S
  refine Group.isFiniteSymmGenSet_iff.mpr
    ⟨hfin.preimage Subtype.val_injective.injOn, h1, ?_, top_unique fun ⟨g, hg⟩ _ ↦ ?_⟩
  · ext u; simp only [Set.mem_inv, S₀]; have hu := Set.ext_iff.mp hinv (u : G)
    exact ⟨fun hu' ↦ by simpa using hu.mp (by simpa using hu'),
      fun hu' ↦ by simpa using hu.mpr hu'⟩
  · have hmap : (Subgroup.closure S₀).map H.subtype = H :=
      (MonoidHom.map_closure H.subtype S₀).trans
        (congrArg Subgroup.closure (image_coe_preimage_closure S))
    obtain ⟨u, hu, hgu⟩ := hmap ▸ hg
    have hueq : u = ⟨g, hg⟩ := Subtype.ext hgu; exact hueq ▸ hu

/-! ### Bounded-Scale Relative Growth and Subgroup Inheritance -/
namespace Group
section BoundedScaleGrowth
/-- The **Breuillard–Green–Tao Bounded-Scale Relative Growth Property** in universe `u`: for all
$C > 0$ and $D \ge 0$, there exist $R_0 \ge 1$ and $S_0 \in \mathbb{N}$ depending only on $(C, D)$
such that for every group $G$ in universe `u` and every `Group.IsFiniteSymmGenSet S`, if
$|S^m| \le C m^D |S|$ for all $1 \le m \le R_0$, then $G$ contains a finite-index subgroup
nilpotent of step at most $S_0$. -/
def BreuillardGreenTaoBoundedScaleGrowth.{u} : Prop :=
  ∀ {C D : ℝ}, 0 < C → 0 ≤ D → ∃ (R₀ S₀ : ℕ), 1 ≤ R₀ ∧
    ∀ (G : Type u) [Group G] (S : Set G), IsFiniteSymmGenSet S →
      (∀ {m : ℕ}, 1 ≤ m → m ≤ R₀ → ((S ^ m).ncard : ℝ) ≤ C * (m : ℝ) ^ D * (S.ncard : ℝ)) →
      ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ IsNilpotentOfStep Γ S₀

/-- Definitional unfolding of `Group.BreuillardGreenTaoBoundedScaleGrowth`. -/
theorem breuillardGreenTaoBoundedScaleGrowth_def.{u} :
    BreuillardGreenTaoBoundedScaleGrowth.{u} =
      (∀ {C D : ℝ}, 0 < C → 0 ≤ D → ∃ (R₀ S₀ : ℕ), 1 ≤ R₀ ∧
        ∀ (G : Type u) [Group G] (S : Set G), IsFiniteSymmGenSet S →
          (∀ {m : ℕ}, 1 ≤ m → m ≤ R₀ → ((S ^ m).ncard : ℝ) ≤ C * (m : ℝ) ^ D * (S.ncard : ℝ)) →
          ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ IsNilpotentOfStep Γ S₀) := rfl

/-- Unfolding characterization of `Group.BreuillardGreenTaoBoundedScaleGrowth`. -/
@[simp, grind =] theorem breuillardGreenTaoBoundedScaleGrowth_iff.{u} :
    BreuillardGreenTaoBoundedScaleGrowth.{u} ↔
      ∀ {C D : ℝ}, 0 < C → 0 ≤ D → ∃ (R₀ S₀ : ℕ), 1 ≤ R₀ ∧
        ∀ (G : Type u) [Group G] (S : Set G), IsFiniteSymmGenSet S →
          (∀ {m : ℕ}, 1 ≤ m → m ≤ R₀ → ((S ^ m).ncard : ℝ) ≤ C * (m : ℝ) ^ D * (S.ncard : ℝ)) →
          ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ IsNilpotentOfStep Γ S₀ := Iff.rfl

/-- **Quantitative Bounded-Scale Relative Growth Deduction** from
`Group.BreuillardGreenTaoVirtualNilpotentEnvelope` with explicit logarithmic nilpotency step bound
$S_0 \le 6 \lfloor 3 (D + 1) \log_2 3 \rfloor + 7$. -/
theorem exists_nilpotent_of_bounded_growth_of_virtualNilpotentEnvelope.{u}
    (hBGT : BreuillardGreenTaoVirtualNilpotentEnvelope.{u}) (C : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ (R₀ S₀ : ℕ), 1 ≤ R₀ ∧ S₀ ≤ 6 * ⌊3 * (D + 1) * Real.logb 2 3⌋₊ + 7 ∧
      ∀ (G : Type u) [Group G] (S : Set G), IsFiniteSymmGenSet S →
        (∀ {m : ℕ}, 1 ≤ m → m ≤ R₀ → ((S ^ m).ncard : ℝ) ≤ C * (m : ℝ) ^ D * (S.ncard : ℝ)) →
        ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ IsNilpotentOfStep Γ S₀ := by
  let C' : ℝ := max C 1; let K : ℝ := (3 : ℝ) ^ (D + 1)
  have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨M, S_step, R, _, hS_step, hEnv⟩ :=
    breuillardGreenTaoVirtualNilpotentEnvelope_iff.mp hBGT (one_le_pow₀ hK1 (n := 3))
  let M₀ : ℕ := max ⌈M⌉₊ 1; have hM₀1 : 1 ≤ M₀ := le_max_right _ _
  have hM_le_M₀ : M ≤ (M₀ : ℝ) := (Nat.le_ceil M).trans (Nat.cast_le.mpr (le_max_left _ _))
  obtain ⟨t, ht⟩ : ∃ t : ℕ, C' * (M₀ : ℝ) ^ D < (3 : ℝ) ^ t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (C' * (M₀ : ℝ) ^ D)
    exact ⟨n, hn.trans_le (by exact_mod_cast (Nat.lt_pow_self (n := n) (by decide : 1 < 3)).le)⟩
  have hlog : Real.logb 2 (K ^ 3) = 3 * (D + 1) * Real.logb 2 3 := by
    dsimp [K]
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (D + 1)) 3, ← Real.rpow_mul (by norm_num) (D + 1) (3 : ℕ),
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]; push_cast; ring
  refine ⟨M₀ * 3 ^ t, S_step + 1, Nat.mul_pos hM₀1 (pow_pos (by decide) t), ?_,
    fun G _ S hS hbound ↦ ?_⟩
  · rw [hlog] at hS_step; have hlb : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
    rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ 3 * (D + 1) * Real.logb 2 3)] at hS_step
    omega
  · have hbound' : ∀ {m : ℕ}, 1 ≤ m → m ≤ M₀ * 3 ^ t →
        ((S ^ m).ncard : ℝ) ≤ C' * (m : ℝ) ^ D * (S.ncard : ℝ) := fun hm1 hmR ↦
      (hbound hm1 hmR).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)) (Nat.cast_nonneg _))
    obtain ⟨j, -, hSM₀_sub, -, hB2fin, hB2approx⟩ :=
      exists_tripling_scale_of_bounded_ncard_pow_le hS.finite hS.one_mem hS.inv_eq_self hM₀1 ht
        hbound'
    set B := S ^ (M₀ * 3 ^ j)
    obtain ⟨G₀, H, hHnorm, henv₀⟩ := hEnv G (B ^ 2) hB2fin hB2approx
    obtain ⟨-, hHfin, -, -, hQstep, ⟨Z, hZfin, -, hZM, hcov⟩⟩ :=
      (isVirtuallyNilpotentEnvelope_iff _ _ _ _ _ _).mp henv₀
    have hSM₀_cov : S ^ M₀ ⊆ Z * (G₀ : Set G) :=
      (hSM₀_sub.trans (Set.subset_pow (Set.one_mem_pow hS.one_mem) (by decide))).trans hcov
    have hZ_le_M₀ : Z.ncard ≤ M₀ := Nat.cast_le.mp (hZM.trans hM_le_M₀)
    have : G₀.FiniteIndex := finiteIndex_of_pow_subset_mul hS G₀ hZfin hZ_le_M₀ hSM₀_cov
    exact exists_finiteIndex_isNilpotentOfStep_of_quotient G₀ H hHfin hQstep

/-- Unconditional deduction of `Group.BreuillardGreenTaoBoundedScaleGrowth` from
`Group.BreuillardGreenTaoVirtualNilpotentEnvelope`. -/
theorem breuillardGreenTaoBoundedScaleGrowth_of_virtualNilpotentEnvelope.{u}
    (hBGT : BreuillardGreenTaoVirtualNilpotentEnvelope.{u}) :
    BreuillardGreenTaoBoundedScaleGrowth.{u} := by
  refine breuillardGreenTaoBoundedScaleGrowth_iff.mpr fun {C _} _ hD ↦ ?_
  obtain ⟨R₀, S₀, hR₀, -, hmain⟩ :=
    exists_nilpotent_of_bounded_growth_of_virtualNilpotentEnvelope hBGT C hD
  exact ⟨R₀, S₀, hR₀, hmain⟩

private lemma exists_finiteIndex_isNilpotentOfStep_of_injective {G₁ G₂ : Type*} [Group G₁]
    [Group G₂] {f : G₁ →* G₂} (hf : Function.Injective f) {Γ : Subgroup G₂}
    (hΓfin : Γ.FiniteIndex) {s : ℕ} (hΓstep : IsNilpotentOfStep Γ s) :
    ∃ Λ : Subgroup G₁, Λ.FiniteIndex ∧ IsNilpotentOfStep Λ s := by
  have : Γ.FiniteIndex := hΓfin; let Λ : Subgroup G₁ := Γ.comap f
  let fΛ : Λ →* Γ := (f.comp Λ.subtype).codRestrict Γ fun u ↦ u.2
  have hfΛ : Function.Injective fΛ := fun _ _ hab ↦ Subtype.ext (hf (congrArg Subtype.val hab))
  exact ⟨Λ, inferInstance,
    (isNilpotentOfStep_congr (MonoidHom.ofInjective hfΛ)).mpr (hΓstep.subgroup fΛ.range)⟩

/-- Subgroup inheritance of finite-index step-$s$ nilpotency: if $\Gamma \le G$ has finite index and
is nilpotent of step at most $s$, then every subgroup $L \le G$ contains a finite-index subgroup
$\Lambda \le L$ nilpotent of step at most $s$. -/
theorem exists_finiteIndex_isNilpotentOfStep_subgroup {G : Type*} [Group G] (L : Subgroup G)
    {Γ : Subgroup G} (hΓfin : Γ.FiniteIndex) {s : ℕ} (hΓstep : IsNilpotentOfStep Γ s) :
    ∃ Λ : Subgroup L, Λ.FiniteIndex ∧ IsNilpotentOfStep Λ s :=
  exists_finiteIndex_isNilpotentOfStep_of_injective (f := L.subtype) Subtype.val_injective hΓfin
    hΓstep

/-- Every subgroup $L \le G$ of a virtually nilpotent group $G$ is virtually nilpotent. -/
theorem isVirtuallyNilpotent_subgroup {G : Type*} [Group G] (L : Subgroup G)
    (hG : IsVirtuallyNilpotent G) : IsVirtuallyNilpotent L := by
  obtain ⟨Γ, s, hΓfin, hΓstep⟩ := (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mp hG
  obtain ⟨Λ, hΛfin, hΛstep⟩ := exists_finiteIndex_isNilpotentOfStep_subgroup L hΓfin hΓstep
  exact (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep L).mpr ⟨Λ, s, hΛfin, hΛstep⟩

/-- Recovery of Gromov's polynomial growth theorem from
`Group.BreuillardGreenTaoBoundedScaleGrowth`: every group $G$ generated by a finite symmetric set
$S$ containing $1$ of polynomial growth (`Group.HasPolynomialGrowthSet S`) is virtually
nilpotent. -/
theorem isVirtuallyNilpotent_of_breuillardGreenTaoBoundedScaleGrowth.{u}
    (hBSG : BreuillardGreenTaoBoundedScaleGrowth.{u}) {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hpoly : HasPolynomialGrowthSet S) : IsVirtuallyNilpotent G := by
  obtain ⟨C, hC, D, hD, hupper⟩ := hasPolynomialGrowthSet_iff.mp hpoly
  obtain ⟨R₀, S₀, -, hmain⟩ := breuillardGreenTaoBoundedScaleGrowth_iff.mp hBSG hC hD
  have hS1 : (1 : ℝ) ≤ (S.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hS.finite).mpr ⟨1, hS.one_mem⟩
  obtain ⟨Γ, hΓfin, hΓstep⟩ := hmain G S hS fun {m} hm1 _ ↦ by
    have hm := hupper m hm1; rw [cayleyGrowth_def] at hm
    exact hm.trans ((mul_one (C * (m : ℝ) ^ D)).symm.le.trans
      (mul_le_mul_of_nonneg_left hS1 (by positivity)))
  exact (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mpr ⟨Γ, S₀, hΓfin, hΓstep⟩
end BoundedScaleGrowth
end Group

/-! ### The Generalized Metric Margulis Property and Small-Scale Deductions -/
namespace Metric
section MetricMargulis
/-- The **Breuillard–Green–Tao Generalized Metric Margulis Property** in universes `(u, v)`: for
every $K \ge 1$, there exist $\varepsilon_0 > 0$ and $S_0 \in \mathbb{N}$ depending only on $K$ with
$S_0 \le 6 \lfloor \log_2 K \rfloor + 7$ such that whenever $\Gamma$ (in universe `u`) acts
metrically properly by isometries on a pseudometric space $X$ (in universe `v`) satisfying
`Metric.HasBoundedFourOnePacking X K`, for every $x \in X$ and $\delta \le \varepsilon_0$ the almost
stabilizer `MulAction.almostStabilizer Γ δ x` is finitely generated and contains a finite-index
subgroup nilpotent of step at most $S_0$. -/
def BreuillardGreenTaoMetricMargulis.{u, v} : Prop :=
  ∀ {K : ℝ}, 1 ≤ K → ∃ (ε₀ : ℝ) (S₀ : ℕ), 0 < ε₀ ∧ S₀ ≤ 6 * ⌊Real.logb 2 K⌋₊ + 7 ∧
    ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
      [IsIsometricSMul Γ X],
      HasBoundedFourOnePacking X K → MulAction.IsMetricallyProperAction Γ X →
      ∀ (x : X) {δ : ℝ}, δ ≤ ε₀ → Group.FG (MulAction.almostStabilizer Γ δ x) ∧
        ∃ Λ : Subgroup (MulAction.almostStabilizer Γ δ x),
          Λ.FiniteIndex ∧ Group.IsNilpotentOfStep Λ S₀

/-- Definitional unfolding of `Metric.BreuillardGreenTaoMetricMargulis`. -/
theorem breuillardGreenTaoMetricMargulis_def.{u, v} :
    BreuillardGreenTaoMetricMargulis.{u, v} =
      (∀ {K : ℝ}, 1 ≤ K → ∃ (ε₀ : ℝ) (S₀ : ℕ), 0 < ε₀ ∧ S₀ ≤ 6 * ⌊Real.logb 2 K⌋₊ + 7 ∧
        ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
          [IsIsometricSMul Γ X],
          HasBoundedFourOnePacking X K → MulAction.IsMetricallyProperAction Γ X →
          ∀ (x : X) {δ : ℝ}, δ ≤ ε₀ → Group.FG (MulAction.almostStabilizer Γ δ x) ∧
            ∃ Λ : Subgroup (MulAction.almostStabilizer Γ δ x),
              Λ.FiniteIndex ∧ Group.IsNilpotentOfStep Λ S₀) := rfl

/-- Unfolding characterization of `Metric.BreuillardGreenTaoMetricMargulis`. -/
@[simp, grind =] theorem breuillardGreenTaoMetricMargulis_iff.{u, v} :
    BreuillardGreenTaoMetricMargulis.{u, v} ↔
      ∀ {K : ℝ}, 1 ≤ K → ∃ (ε₀ : ℝ) (S₀ : ℕ), 0 < ε₀ ∧ S₀ ≤ 6 * ⌊Real.logb 2 K⌋₊ + 7 ∧
        ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
          [IsIsometricSMul Γ X],
          HasBoundedFourOnePacking X K → MulAction.IsMetricallyProperAction Γ X →
          ∀ (x : X) {δ : ℝ}, δ ≤ ε₀ → Group.FG (MulAction.almostStabilizer Γ δ x) ∧
            ∃ Λ : Subgroup (MulAction.almostStabilizer Γ δ x),
              Λ.FiniteIndex ∧ Group.IsNilpotentOfStep Λ S₀ := Iff.rfl

/-- Under `Metric.BreuillardGreenTaoMetricMargulis`, for every $K \ge 1$ there exists a universal
threshold $\varepsilon_0 > 0$ such that every almost stabilizer $\Gamma_\delta(x)$
($\delta \le \varepsilon_0$) of a metrically proper isometric action on a pseudometric space with
bounded $(4, 1)$-packing constant $K$ is finitely generated and virtually nilpotent. -/
theorem isVirtuallyNilpotent_almostStabilizer_of_breuillardGreenTaoMetricMargulis.{u, v}
    (hMM : BreuillardGreenTaoMetricMargulis.{u, v}) {K : ℝ} (hK : 1 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
        [IsIsometricSMul Γ X],
        HasBoundedFourOnePacking X K → MulAction.IsMetricallyProperAction Γ X →
        ∀ (x : X) {δ : ℝ}, δ ≤ ε₀ → Group.FG (MulAction.almostStabilizer Γ δ x) ∧
          Group.IsVirtuallyNilpotent (MulAction.almostStabilizer Γ δ x) := by
  obtain ⟨ε₀, S₀, hε₀, -, hmain⟩ := breuillardGreenTaoMetricMargulis_iff.mp hMM hK
  refine ⟨ε₀, hε₀, fun Γ _ X _ _ _ hpack hprop x {δ} hδ ↦ ?_⟩
  obtain ⟨hfg, Λ, hΛfin, hΛstep⟩ := hmain Γ X hpack hprop x hδ
  exact ⟨hfg,
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep _).mpr ⟨Λ, S₀, hΛfin, hΛstep⟩⟩

/-- **Global Virtual Nilpotency from Small-Displacement Generators**: under
`Metric.BreuillardGreenTaoMetricMargulis`, for every $K \ge 1$ there exists $\varepsilon_0 > 0$
such that if $\Gamma$ acts metrically properly by isometries on a pseudometric space $X$ with
bounded $(4, 1)$-packing constant $K$ and is generated by a subset $T \subseteq \Gamma$ displacing
some basepoint $x \in X$ by strictly less than $\varepsilon_0$, then $\Gamma$ is finitely generated
and virtually nilpotent. -/
theorem isVirtuallyNilpotent_of_breuillardGreenTaoMetricMargulis_of_closure.{u, v}
    (hMM : BreuillardGreenTaoMetricMargulis.{u, v}) {K : ℝ} (hK : 1 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
        [IsIsometricSMul Γ X],
        HasBoundedFourOnePacking X K → MulAction.IsMetricallyProperAction Γ X →
        ∀ (T : Set Γ) (x : X), Subgroup.closure T = ⊤ → (∀ γ ∈ T, dist (γ • x) x < ε₀) →
          Group.FG Γ ∧ Group.IsVirtuallyNilpotent Γ := by
  obtain ⟨ε₀, S₀, hε₀, -, hmain⟩ := breuillardGreenTaoMetricMargulis_iff.mp hMM hK
  refine ⟨ε₀, hε₀, fun Γ _ X _ _ _ hpack hprop T x hT hdisp ↦ ?_⟩
  have htop : MulAction.almostStabilizer Γ ε₀ x = ⊤ :=
    top_unique (hT ▸ Subgroup.closure_mono fun γ hγ ↦ hdisp γ hγ)
  obtain ⟨hfgH, Λ, hΛfin, hΛstep⟩ := hmain Γ X hpack hprop x le_rfl
  let e : MulAction.almostStabilizer Γ ε₀ x ≃* Γ :=
    (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  have : Group.FG (MulAction.almostStabilizer Γ ε₀ x) := hfgH
  have hfgΓ : Group.FG Γ := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨Λ', hΛ'fin, hΛ'step⟩ :=
    Group.exists_finiteIndex_isNilpotentOfStep_of_injective (f := e.symm.toMonoidHom)
      e.symm.injective hΛfin hΛstep
  exact ⟨hfgΓ,
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep Γ).mpr ⟨Λ', S₀, hΛ'fin, hΛ'step⟩⟩

/-- **Unconditional Small-Scale Metric Margulis Deduction** from
`Group.BreuillardGreenTaoBoundedScaleGrowth`: for all $K > 0$, $r_0 > 0$, and $D \ge 0$, there exist
$\varepsilon_0 > 0$ and $S_0 \in \mathbb{N}$ depending only on $(K, r_0, D)$ such that for every
pseudometric space $X$ satisfying `Metric.HasUniformSmallScalePacking X K r₀ D` and every metrically
proper isometric action of $\Gamma$ on $X$, every almost stabilizer $\Gamma_\delta(x)$
($\delta \le \varepsilon_0$) is finitely generated and contains a finite-index subgroup nilpotent of
step at most $S_0$. -/
theorem exists_almostStabilizer_nilpotent_of_hasUniformSmallScalePacking.{u, v}
    (hBSG : Group.BreuillardGreenTaoBoundedScaleGrowth.{u}) {K r₀ D : ℝ} (hK : 0 < K)
    (hr₀ : 0 < r₀) (hD : 0 ≤ D) :
    ∃ (ε₀ : ℝ) (S₀ : ℕ), 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
        [IsIsometricSMul Γ X],
        HasUniformSmallScalePacking X K r₀ D → MulAction.IsMetricallyProperAction Γ X →
        ∀ (x : X) {δ : ℝ}, δ ≤ ε₀ → Group.FG (MulAction.almostStabilizer Γ δ x) ∧
          ∃ Λ : Subgroup (MulAction.almostStabilizer Γ δ x),
            Λ.FiniteIndex ∧ Group.IsNilpotentOfStep Λ S₀ := by
  obtain ⟨R₀, S₀, hR₀, hBSG_main⟩ :=
    Group.breuillardGreenTaoBoundedScaleGrowth_iff.mp hBSG (by positivity : 0 < K * (2 : ℝ) ^ D) hD
  let ε₀ : ℝ := r₀ / (2 * (R₀ : ℝ))
  have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀
  have hε₀ : 0 < ε₀ := div_pos hr₀ (by positivity)
  refine ⟨ε₀, S₀, hε₀, fun Γ _ X _ _ _ hpack hprop x {δ} hδ ↦ ⟨hprop.fg_almostStabilizer δ x, ?_⟩⟩
  have hε_le : 2 * (R₀ : ℝ) * ε₀ ≤ r₀ := by dsimp [ε₀]; rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨hBfin, h1B, hinvB, hBpow⟩ :=
    ncard_pow_orbitReturnSet_le_of_hasUniformSmallScalePacking hpack hprop x hε₀ hε_le
  set B := MulAction.orbitReturnSet Γ x (2 * ε₀); let H : Subgroup Γ := Subgroup.closure B
  let BH : Set H := (Subtype.val : H → Γ) ⁻¹' B
  have hBH_img : (Subtype.val : H → Γ) '' BH = B := image_coe_preimage_closure B
  have hBH_pow_img : ∀ m : ℕ, (Subtype.val : H → Γ) '' (BH ^ m) = B ^ m := fun m ↦ by
    simpa [hBH_img] using Set.image_pow H.subtype BH m
  have hBH_bound : ∀ {m : ℕ}, 1 ≤ m → m ≤ R₀ →
      ((BH ^ m).ncard : ℝ) ≤ K * (2 : ℝ) ^ D * (m : ℝ) ^ D * (BH.ncard : ℝ) :=
    fun {m} hm1 hmR₀ ↦ by
      have hm_eq : (BH ^ m).ncard = (B ^ m).ncard := by
        rw [← hBH_pow_img, Set.ncard_image_of_injective _ Subtype.val_injective]
      have h1_eq : BH.ncard = B.ncard := by
        rw [← hBH_img, Set.ncard_image_of_injective _ Subtype.val_injective]
      rw [hm_eq, h1_eq]; have hbm := hBpow hm1 hmR₀
      rwa [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← mul_assoc] at hbm
  obtain ⟨Γ₀, hΓ₀fin, hΓ₀step⟩ :=
    hBSG_main H BH (isFiniteSymmGenSet_preimage_closure hBfin h1B hinvB) hBH_bound
  have hδ_le_H : MulAction.almostStabilizer Γ δ x ≤ H :=
    Subgroup.closure_mono fun g hg ↦ by
      rw [MulAction.mem_almostStabilizerGenSet_iff] at hg
      exact MulAction.mem_orbitReturnSet_iff.mpr (by linarith)
  exact Group.exists_finiteIndex_isNilpotentOfStep_of_injective
    (f := Subgroup.inclusion hδ_le_H) (Subgroup.inclusion_injective hδ_le_H) hΓ₀fin hΓ₀step

/-- Specialization of `Metric.exists_almostStabilizer_nilpotent_of_hasUniformSmallScalePacking`
directly under `Group.BreuillardGreenTaoVirtualNilpotentEnvelope`. -/
theorem exists_almostStabilizer_nilpotent_of_virtualNilpotentEnvelope.{u, v}
    (hBGT : Group.BreuillardGreenTaoVirtualNilpotentEnvelope.{u}) {K r₀ D : ℝ} (hK : 0 < K)
    (hr₀ : 0 < r₀) (hD : 0 ≤ D) :
    ∃ (ε₀ : ℝ) (S₀ : ℕ), 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
        [IsIsometricSMul Γ X],
        HasUniformSmallScalePacking X K r₀ D → MulAction.IsMetricallyProperAction Γ X →
        ∀ (x : X) {δ : ℝ}, δ ≤ ε₀ → Group.FG (MulAction.almostStabilizer Γ δ x) ∧
          ∃ Λ : Subgroup (MulAction.almostStabilizer Γ δ x),
            Λ.FiniteIndex ∧ Group.IsNilpotentOfStep Λ S₀ :=
  exists_almostStabilizer_nilpotent_of_hasUniformSmallScalePacking
    (Group.breuillardGreenTaoBoundedScaleGrowth_of_virtualNilpotentEnvelope hBGT) hK hr₀ hD
end MetricMargulis

section MetricMargulisReduction
private lemma exists_finiteIndex_isNilpotentOfStep_of_quotient_self {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (hHfin : (H : Set G).Finite) {s : ℕ}
    (hnil : Group.IsNilpotentOfStep (G ⧸ H) s) :
    ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ Group.IsNilpotentOfStep Γ (s + 1) := by
  have : Finite H := hHfin.to_subtype
  exact ⟨Subgroup.centralizer (H : Set G), Group.ker_conjNormal_eq_centralizer H ▸ inferInstance,
    Group.isNilpotentOfStep_centralizer_of_quotient H hnil⟩

private lemma exists_finiteIndex_isNilpotentOfStep_of_subgroupOf {Γ : Type*} [Group Γ]
    {Λ₀ G₀ : Subgroup Γ} (hG₀'fin : (G₀.subgroupOf Λ₀).FiniteIndex) {Γ₁ : Subgroup G₀}
    (hΓ₁fin : Γ₁.FiniteIndex) {s : ℕ} (hΓ₁step : Group.IsNilpotentOfStep Γ₁ s) :
    ∃ Λ : Subgroup Λ₀, Λ.FiniteIndex ∧ Group.IsNilpotentOfStep Λ s := by
  let G₀' : Subgroup Λ₀ := G₀.subgroupOf Λ₀
  let f : G₀' →* G₀ := (Λ₀.subtype.comp G₀'.subtype).codRestrict G₀ fun u ↦ u.2
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : G₀ → Γ) h))
  obtain ⟨Λ₁, hΛ₁fin, hΛ₁step⟩ :=
    Group.exists_finiteIndex_isNilpotentOfStep_of_injective hf hΓ₁fin hΓ₁step
  have : G₀'.FiniteIndex := hG₀'fin
  have : Λ₁.FiniteIndex := hΛ₁fin
  let Λ : Subgroup Λ₀ := Λ₁.map G₀'.subtype
  have hle : Λ ≤ G₀' := Subgroup.map_subtype_le Λ₁
  have hrel : Λ.relIndex G₀' = Λ₁.index := by
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Λ₁.comap_map_eq_self_of_injective G₀'.subtype_injective]
  have hΛfin : Λ.FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index hle, hrel]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  exact ⟨Λ, hΛfin,
    (Group.isNilpotentOfStep_congr (Λ₁.equivMapOfInjective G₀'.subtype G₀'.subtype_injective)).mp
      hΛ₁step⟩

/-- Under standard Lean axioms, deduction of `Metric.BreuillardGreenTaoMetricMargulis` from
`Group.BreuillardGreenTaoVirtualNilpotentEnvelope`: for $K \ge 1$ with envelope covering constant
$M \ge 1$ and quotient nilpotency step $s$, setting $M_0 = \max(\lceil M \rceil, 1)$ and
$\varepsilon_0 = 2 / M_0$ forces $S_\delta(\Gamma, x)^{M_0}$ to land in the finite $K$-approximate
subgroup `MulAction.orbitReturnSet Γ x 2`, whence left-coset stabilization and centralizer descent
yield a finite-index step-$(s + 1)$ nilpotent subgroup of `MulAction.almostStabilizer Γ δ x`. -/
theorem breuillardGreenTaoMetricMargulis_of_virtualNilpotentEnvelope.{u, v}
    (hBGT : Group.BreuillardGreenTaoVirtualNilpotentEnvelope.{u}) :
    BreuillardGreenTaoMetricMargulis.{u, v} := by
  refine breuillardGreenTaoMetricMargulis_iff.mpr fun {K} hK ↦ ?_
  obtain ⟨M, s, r, -, hslog, hEnv⟩ :=
    Group.breuillardGreenTaoVirtualNilpotentEnvelope_iff.mp hBGT hK
  have hlog_nonneg : 0 ≤ Real.logb 2 K := Real.logb_nonneg (by norm_num) hK
  have hs_nat : s ≤ 6 * ⌊Real.logb 2 K⌋₊ + 6 := by
    rw [← Int.natCast_floor_eq_floor hlog_nonneg] at hslog
    exact_mod_cast hslog
  let M₀ : ℕ := max ⌈M⌉₊ 1
  have hM₀1 : 1 ≤ M₀ := le_max_right _ _
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀1
  have hM_le_M₀ : M ≤ (M₀ : ℝ) := (Nat.le_ceil M).trans (Nat.cast_le.mpr (le_max_left _ _))
  let ε₀ : ℝ := 2 / (M₀ : ℝ)
  have hε₀ : 0 < ε₀ := div_pos (by norm_num) hM₀_pos
  refine ⟨ε₀, s + 1, hε₀, by omega,
    fun Γ _ X _ _ _ hpack hprop x {δ} hδ ↦ ⟨hprop.fg_almostStabilizer δ x, ?_⟩⟩
  rcases le_or_gt δ 0 with hδ0 | hδpos
  · set Λ₀ := MulAction.almostStabilizer Γ δ x
    have hbot : Λ₀ = ⊥ := MulAction.almostStabilizer_eq_bot_of_nonpos hδ0 x
    have : Subsingleton (⊤ : Subgroup Λ₀) := ⟨fun a b ↦ Subtype.ext (Subtype.ext (by
      have ha : (a.1 : Γ) = 1 := Subgroup.mem_bot.mp (hbot ▸ a.1.2)
      have hb : (b.1 : Γ) = 1 := Subgroup.mem_bot.mp (hbot ▸ b.1.2)
      exact ha.trans hb.symm))⟩
    refine ⟨⊤, inferInstance, Group.isNilpotentOfStep_iff.mpr (eq_bot_iff.mpr fun u _ ↦ ?_)⟩
    exact Subgroup.mem_bot.mpr (Subsingleton.elim u 1)
  · classical
    obtain ⟨hAfin, hA⟩ := isApproximateSubgroup_orbitReturnSet_two hpack hprop x
    set A := MulAction.orbitReturnSet Γ x 2
    obtain ⟨G₀, H, hHnorm, henv₀⟩ := hEnv Γ A hAfin hA
    obtain ⟨-, hHfin, -, -, hnil, ⟨Z, hZfin, -, hZM, hZcov⟩⟩ :=
      (Group.isVirtuallyNilpotentEnvelope_iff _ _ _ _ _ _).mp henv₀
    set Λ₀ := MulAction.almostStabilizer Γ δ x
    set S₀' : Set Λ₀ := (Subtype.val : Λ₀ → Γ) ⁻¹' MulAction.almostStabilizerGenSet Γ δ x
    have hS₀' : Group.IsFiniteSymmGenSet S₀' :=
      hprop.isFiniteSymmGenSet_preimage_almostStabilizer hδpos x
    let G₀' : Subgroup Λ₀ := G₀.subgroupOf Λ₀
    have hS₀'_img : (Subtype.val : Λ₀ → Γ) '' S₀' = MulAction.almostStabilizerGenSet Γ δ x :=
      image_coe_preimage_closure _
    have hpow_img : (Subtype.val : Λ₀ → Γ) '' (S₀' ^ M₀) =
        MulAction.almostStabilizerGenSet Γ δ x ^ M₀ := by
      simpa [hS₀'_img] using Set.image_pow Λ₀.subtype S₀' M₀
    have hpow_sub_Z : ∀ w ∈ S₀' ^ M₀, (w : Γ) ∈ Z * (G₀ : Set Γ) := fun w hw ↦ by
      have hw_pow : (w : Γ) ∈ MulAction.almostStabilizerGenSet Γ δ x ^ M₀ :=
        hpow_img ▸ ⟨w, hw, rfl⟩
      have hdist : dist ((w : Γ) • x) x ≤ (M₀ : ℝ) * δ :=
        MulAction.dist_smul_le_of_mem_pow_almostStabilizerGenSet hw_pow
      have hle2 : (M₀ : ℝ) * δ ≤ 2 := by
        calc (M₀ : ℝ) * δ ≤ (M₀ : ℝ) * ε₀ := mul_le_mul_of_nonneg_left hδ hM₀_pos.le
          _ = 2 := by dsimp [ε₀]; rw [mul_div_cancel₀ _ hM₀_pos.ne']
      exact hZcov (MulAction.mem_orbitReturnSet_iff.mpr (hdist.trans hle2))
    let Zhit : Set Γ := {z : Γ | z ∈ Z ∧ ∃ w ∈ S₀' ^ M₀, ∃ g ∈ G₀, z * g = (w : Γ)}
    have hZhit_sub : Zhit ⊆ Z := fun _ hz ↦ hz.1
    have hZhit_fin : Zhit.Finite := hZfin.subset hZhit_sub
    let pick : Γ → Λ₀ := fun z ↦
      if h : ∃ w ∈ S₀' ^ M₀, ∃ g ∈ G₀, z * g = (w : Γ) then h.choose else 1
    have hpick : ∀ {z : Γ}, z ∈ Zhit →
        pick z ∈ S₀' ^ M₀ ∧ ∃ g ∈ G₀, z * g = (pick z : Γ) := fun hz ↦ by
      have hex := hz.2; simp only [pick, hex, ↓reduceDIte]; exact hex.choose_spec
    let Z' : Set Λ₀ := pick '' Zhit
    have hZ'fin : Z'.Finite := hZhit_fin.image pick
    have hZ'card : Z'.ncard ≤ M₀ :=
      ((Set.ncard_image_le hZhit_fin).trans (Set.ncard_le_ncard hZhit_sub hZfin)).trans
        (Nat.cast_le.mp (hZM.trans hM_le_M₀))
    have hZ'cov : S₀' ^ M₀ ⊆ Z' * (G₀' : Set Λ₀) := fun w hw ↦ by
      obtain ⟨z, hzZ, g, hgG₀, hzg⟩ := hpow_sub_Z w hw
      have hz : z ∈ Zhit := ⟨hzZ, w, hw, g, hgG₀, hzg⟩
      obtain ⟨-, g₀, hg₀G₀, hzg₀⟩ := hpick hz
      refine ⟨pick z, ⟨z, hz, rfl⟩, (pick z)⁻¹ * w, ?_, mul_inv_cancel_left (pick z) w⟩
      change ((pick z : Γ)⁻¹ * (w : Γ)) ∈ G₀
      rw [← hzg₀, ← hzg]
      have heq : (z * g₀)⁻¹ * (z * g) = g₀⁻¹ * g := by group
      rw [heq]
      exact G₀.mul_mem (G₀.inv_mem hg₀G₀) hgG₀
    have hG₀'fin : G₀'.FiniteIndex :=
      Group.finiteIndex_of_pow_subset_mul hS₀' G₀' hZ'fin hZ'card hZ'cov
    obtain ⟨Γ₁, hΓ₁fin, hΓ₁step⟩ :=
      exists_finiteIndex_isNilpotentOfStep_of_quotient_self H hHfin hnil
    exact exists_finiteIndex_isNilpotentOfStep_of_subgroupOf hG₀'fin hΓ₁fin hΓ₁step
end MetricMargulisReduction
end Metric

/-! ### Unconditional Breuillard–Green–Tao Bounded-Scale Growth and Metric Margulis Corollaries -/
section CanonicalMegatheoremCorollaries
/-- Unconditional **Breuillard–Green–Tao Bounded-Scale Relative Growth Property**
(`Group.BreuillardGreenTaoBoundedScaleGrowth`) in every universe `u`. -/
theorem Group.breuillardGreenTaoBoundedScaleGrowth.{u} :
    Group.BreuillardGreenTaoBoundedScaleGrowth.{u} :=
  Group.breuillardGreenTaoBoundedScaleGrowth_of_virtualNilpotentEnvelope.{u}
    Group.breuillardGreenTaoVirtualNilpotentEnvelope.{u}

/-- Unconditional **Breuillard–Green–Tao Generalized Metric Margulis Property**
(`Metric.BreuillardGreenTaoMetricMargulis`) in all universes `(u, v)`. -/
theorem Metric.breuillardGreenTaoMetricMargulis.{u, v} :
    Metric.BreuillardGreenTaoMetricMargulis.{u, v} :=
  Metric.breuillardGreenTaoMetricMargulis_of_virtualNilpotentEnvelope.{u, v}
    Group.breuillardGreenTaoVirtualNilpotentEnvelope.{u}

/-- **Generalized Metric Margulis Lemma**: for every $K \ge 1$, there exists a universal threshold
$\varepsilon_0 > 0$ depending only on $K$ such that whenever a group $\Gamma$ acts metrically
properly by isometries on a pseudometric space $X$ satisfying `Metric.HasBoundedFourOnePacking X K`,
every almost stabilizer `MulAction.almostStabilizer Γ δ x` with $\delta \le \varepsilon_0$ is
finitely generated and virtually nilpotent. -/
theorem Metric.isVirtuallyNilpotent_almostStabilizer_of_hasBoundedFourOnePacking.{u, v}
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
        [IsIsometricSMul Γ X],
        Metric.HasBoundedFourOnePacking X K → MulAction.IsMetricallyProperAction Γ X →
        ∀ (x : X) {δ : ℝ}, δ ≤ ε₀ → Group.FG (MulAction.almostStabilizer Γ δ x) ∧
          Group.IsVirtuallyNilpotent (MulAction.almostStabilizer Γ δ x) :=
  Metric.isVirtuallyNilpotent_almostStabilizer_of_breuillardGreenTaoMetricMargulis.{u, v}
    Metric.breuillardGreenTaoMetricMargulis.{u, v} hK

/-- **Global Virtual Nilpotency from Small-Displacement Generators**: for every $K \ge 1$, there
exists a universal threshold $\varepsilon_0 > 0$ depending only on $K$ such that whenever a group
$\Gamma$ acts metrically properly by isometries on a pseudometric space $X$ satisfying
`Metric.HasBoundedFourOnePacking X K` and is generated by a subset $T \subseteq \Gamma$ displacing
some basepoint $x \in X$ by strictly less than $\varepsilon_0$, the group $\Gamma$ is finitely
generated and virtually nilpotent. -/
theorem Metric.isVirtuallyNilpotent_of_small_displacement_generators.{u, v}
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
        [IsIsometricSMul Γ X],
        Metric.HasBoundedFourOnePacking X K → MulAction.IsMetricallyProperAction Γ X →
        ∀ (T : Set Γ) (x : X), Subgroup.closure T = ⊤ → (∀ γ ∈ T, dist (γ • x) x < ε₀) →
          Group.FG Γ ∧ Group.IsVirtuallyNilpotent Γ :=
  Metric.isVirtuallyNilpotent_of_breuillardGreenTaoMetricMargulis_of_closure.{u, v}
    Metric.breuillardGreenTaoMetricMargulis.{u, v} hK

/-- **Uniform Small-Scale Metric Margulis Theorem**: for all $K > 0$, $r_0 > 0$, and $D \ge 0$,
there exist $\varepsilon_0 > 0$ and $S_0 \in \mathbb{N}$ depending only on $(K, r_0, D)$ such that
whenever a group $\Gamma$ acts metrically properly by isometries on a pseudometric space $X$
satisfying `Metric.HasUniformSmallScalePacking X K r₀ D`, every almost stabilizer
`MulAction.almostStabilizer Γ δ x` with $\delta \le \varepsilon_0$ is finitely generated and
contains a finite-index subgroup nilpotent of step at most $S_0$. -/
theorem Metric.exists_almostStabilizer_nilpotent_of_uniformSmallScalePacking.{u, v}
    {K r₀ D : ℝ} (hK : 0 < K) (hr₀ : 0 < r₀) (hD : 0 ≤ D) :
    ∃ (ε₀ : ℝ) (S₀ : ℕ), 0 < ε₀ ∧
      ∀ (Γ : Type u) [Group Γ] (X : Type v) [PseudoMetricSpace X] [MulAction Γ X]
        [IsIsometricSMul Γ X],
        Metric.HasUniformSmallScalePacking X K r₀ D → MulAction.IsMetricallyProperAction Γ X →
        ∀ (x : X) {δ : ℝ}, δ ≤ ε₀ → Group.FG (MulAction.almostStabilizer Γ δ x) ∧
          ∃ Λ : Subgroup (MulAction.almostStabilizer Γ δ x),
            Λ.FiniteIndex ∧ Group.IsNilpotentOfStep Λ S₀ :=
  Metric.exists_almostStabilizer_nilpotent_of_virtualNilpotentEnvelope.{u, v}
    Group.breuillardGreenTaoVirtualNilpotentEnvelope.{u} hK hr₀ hD
end CanonicalMegatheoremCorollaries

/-! ### standard Lean axioms Metric Margulis Base-Case Witness and Hypothesis-Sharpness
Counterexamples -/
namespace Metric
section MetricMargulisWitnessesAndCounterexamples
private lemma not_isVirtuallyNilpotent_of_almostStabilizer_eq_top {X : Type*} [PseudoMetricSpace X]
    [MulAction (FreeGroup (Fin 2)) X] {ε : ℝ} {x : X}
    (htop : MulAction.almostStabilizer (FreeGroup (Fin 2)) ε x = ⊤) :
    ¬ Group.IsVirtuallyNilpotent (MulAction.almostStabilizer (FreeGroup (Fin 2)) ε x) := by
  intro hvn
  obtain ⟨Λ, s, hΛfin, hΛstep⟩ :=
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep _).mp hvn
  let e : MulAction.almostStabilizer (FreeGroup (Fin 2)) ε x ≃* FreeGroup (Fin 2) :=
    (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  obtain ⟨Λ', hΛ'fin, hΛ'step⟩ :=
    Group.exists_finiteIndex_isNilpotentOfStep_of_injective (f := e.symm.toMonoidHom)
      e.symm.injective hΛfin hΛstep
  exact Group.not_isVirtuallyNilpotent_freeGroup_fin_two
    ((Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep _).mpr ⟨Λ', s, hΛ'fin, hΛ'step⟩)

@[instance_reducible]
private def intTransMulAction : MulAction (Multiplicative ℤ) ℝ where
  smul g x := (g.toAdd : ℝ) + x
  one_smul x := by change ((1 : Multiplicative ℤ).toAdd : ℝ) + x = x; simp
  mul_smul g h x := by
    change ((g * h).toAdd : ℝ) + x = (g.toAdd : ℝ) + ((h.toAdd : ℝ) + x)
    rw [toAdd_mul, Int.cast_add, add_assoc]

private lemma intTransIsIsometricSMul :
    @IsIsometricSMul (Multiplicative ℤ) ℝ _ intTransMulAction.toSMul :=
  let _ : MulAction (Multiplicative ℤ) ℝ := intTransMulAction
  ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ by
    change dist ((g.toAdd : ℝ) + x) ((g.toAdd : ℝ) + y) = dist x y; simp [Real.dist_eq]⟩

@[instance_reducible]
private def trivialMulAction (G X : Type*) [Monoid G] : MulAction G X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[instance_reducible]
private noncomputable def rescaledWordMetricSpace {G : Type*} [Group G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) {c : ℝ} (hc : 0 < c) : MetricSpace G where
  dist g h := c * (Group.cayleyWordDist S g h : ℝ)
  dist_self g := by simp
  dist_comm g h := by rw [hS.cayleyWordDist_comm]
  dist_triangle g h k := by
    calc c * (Group.cayleyWordDist S g k : ℝ)
        ≤ c * ((Group.cayleyWordDist S g h + Group.cayleyWordDist S h k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hS.cayleyWordDist_triangle g h k)) hc.le
      _ = c * (Group.cayleyWordDist S g h : ℝ) + c * (Group.cayleyWordDist S h k : ℝ) := by
          push_cast; ring
  eq_of_dist_eq_zero {g h} h0 :=
    (hS.cayleyWordDist_eq_zero_iff g h).mp
      (Nat.cast_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc.ne'))

@[instance_reducible]
private def prodLeftMulAction (G Y : Type*) [Monoid G] : MulAction G (G × Y) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g₁ g₂ p := Prod.ext (mul_assoc g₁ g₂ p.1) rfl

/-- Base-case (under standard Lean axioms) witness for the generalized metric Margulis lemma:
`Multiplicative ℤ` acting
metrically properly by isometric integer translations on $\mathbb{R}$ (which satisfies
`Metric.HasBoundedFourOnePacking ℝ 4`) has trivial almost stabilizer
`MulAction.almostStabilizer (Multiplicative ℤ) δ x = ⊥` whenever $\delta \le 1$, and has every
almost stabilizer `MulAction.almostStabilizer (Multiplicative ℤ) δ x` finitely generated and
abelian (step-$1$ nilpotent of index $1$) for all $x, \delta \in \mathbb{R}$. -/
theorem exists_almostStabilizer_nilpotent_int_real :
    ∃ (_ : MulAction (Multiplicative ℤ) ℝ) (_ : IsIsometricSMul (Multiplicative ℤ) ℝ),
      HasBoundedFourOnePacking ℝ 4 ∧
      MulAction.IsMetricallyProperAction (Multiplicative ℤ) ℝ ∧
      (∀ (x : ℝ) {δ : ℝ}, δ ≤ 1 → MulAction.almostStabilizer (Multiplicative ℤ) δ x = ⊥) ∧
      ∀ (x δ : ℝ), Group.FG (MulAction.almostStabilizer (Multiplicative ℤ) δ x) ∧
        ∃ Λ : Subgroup (MulAction.almostStabilizer (Multiplicative ℤ) δ x),
          Λ.FiniteIndex ∧ Λ.index = 1 ∧ Group.IsNilpotentOfStep Λ 1 := by
  let act := intTransMulAction
  let _ : MulAction (Multiplicative ℤ) ℝ := act
  have hiso : IsIsometricSMul (Multiplicative ℤ) ℝ := intTransIsIsometricSMul
  have hprop : MulAction.IsMetricallyProperAction (Multiplicative ℤ) ℝ := by
    refine MulAction.isMetricallyProperAction_iff_of_nonneg.mpr fun x {R} _ ↦ ?_
    let N : ℤ := ⌊R⌋ + 1
    refine ((Set.finite_Icc (-N) N).image Multiplicative.ofAdd).subset fun g hg ↦ ?_
    change |(g.toAdd : ℝ) + x - x| ≤ R at hg; rw [add_sub_cancel_right, abs_le] at hg
    have hhi : (g.toAdd : ℝ) < (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Int.lt_floor_add_one R]
    have hlo : ((-N : ℤ) : ℝ) < (g.toAdd : ℝ) := by
      dsimp [N]; push_cast; linarith [Int.lt_floor_add_one R]
    exact ⟨g.toAdd, ⟨(Int.cast_lt.mp hlo).le, (Int.cast_lt.mp hhi).le⟩, rfl⟩
  have htriv : ∀ (x : ℝ) {δ : ℝ}, δ ≤ 1 →
      MulAction.almostStabilizer (Multiplicative ℤ) δ x = ⊥ := fun x {δ} hδ ↦ by
    refine eq_bot_iff.mpr ((Subgroup.closure_le ⊥).mpr fun g hg ↦ ?_)
    have hlt : |(g.toAdd : ℝ)| < 1 := by
      change |(g.toAdd : ℝ) + x - x| < δ at hg
      rw [add_sub_cancel_right] at hg
      exact hg.trans_le hδ
    have hz : g.toAdd = 0 := by
      rw [abs_lt] at hlt
      have hhi : g.toAdd < 1 := by exact_mod_cast hlt.2
      have hlo : -1 < g.toAdd := by exact_mod_cast hlt.1
      omega
    exact Subgroup.mem_bot.mpr (Multiplicative.toAdd.injective (by simpa using hz))
  refine ⟨act, hiso, hasBoundedFourOnePacking_real, hprop, htriv, fun x δ ↦
    ⟨hprop.fg_almostStabilizer δ x, ⊤, inferInstance, Subgroup.index_top,
      Group.isNilpotentOfStep_one_of_commGroup _⟩⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping
`MulAction.IsMetricallyProperAction`):
the trivial isometric action of `FreeGroup (Fin 2)` on $\mathbb{R}$ (which satisfies
`Metric.HasBoundedFourOnePacking ℝ 4`) fails `MulAction.IsMetricallyProperAction`, and for every
$x \in \mathbb{R}$ and every $\delta > 0$, `MulAction.almostStabilizer (FreeGroup (Fin 2)) δ x` is
not virtually nilpotent. -/
theorem not_isVirtuallyNilpotent_almostStabilizer_of_not_proper_freeGroup_fin_two :
    ∃ (_ : MulAction (FreeGroup (Fin 2)) ℝ) (_ : IsIsometricSMul (FreeGroup (Fin 2)) ℝ),
      HasBoundedFourOnePacking ℝ 4 ∧
      ¬ MulAction.IsMetricallyProperAction (FreeGroup (Fin 2)) ℝ ∧
      ∀ (x : ℝ) {δ : ℝ}, 0 < δ →
        ¬ Group.IsVirtuallyNilpotent (MulAction.almostStabilizer (FreeGroup (Fin 2)) δ x) := by
  let act := trivialMulAction (FreeGroup (Fin 2)) ℝ
  let _ : MulAction (FreeGroup (Fin 2)) ℝ := act
  have hiso : IsIsometricSMul (FreeGroup (Fin 2)) ℝ := ⟨fun _ ↦ isometry_id⟩
  refine ⟨act, hiso, hasBoundedFourOnePacking_real, ?_, fun x {δ} hδ ↦ ?_⟩
  · intro hprop
    have huniv : MulAction.orbitReturnSet (FreeGroup (Fin 2)) (0 : ℝ) 0 = Set.univ := by
      ext g; change dist (0 : ℝ) 0 ≤ 0 ↔ True; simp
    have : Finite (FreeGroup (Fin 2)) := Set.finite_univ_iff.mp (huniv ▸ hprop 0 0)
    exact Group.not_isVirtuallyNilpotent_freeGroup_fin_two ⟨⊥, inferInstance, inferInstance⟩
  · have htop : MulAction.almostStabilizer (FreeGroup (Fin 2)) δ x = ⊤ :=
      top_unique fun g _ ↦ Subgroup.subset_closure (by change dist x x < δ; simpa using hδ)
    exact not_isVirtuallyNilpotent_of_almostStabilizer_eq_top htop

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping
`Metric.HasBoundedFourOnePacking`): for
every $\varepsilon_0 > 0$, there exist a metric space $X$ failing
`Metric.HasBoundedFourOnePacking X K` for every $K \in \mathbb{R}$, a metrically proper isometric
action of `FreeGroup (Fin 2)` on $X$, and a basepoint $x \in X$ such that
`MulAction.almostStabilizer (FreeGroup (Fin 2)) ε₀ x` is not virtually nilpotent. -/
theorem exists_metricallyProper_isometric_not_virtuallyNilpotent_almostStabilizer
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MulAction (FreeGroup (Fin 2)) X)
      (_ : IsIsometricSMul (FreeGroup (Fin 2)) X) (x : X),
      (∀ K : ℝ, ¬ HasBoundedFourOnePacking X K) ∧
      MulAction.IsMetricallyProperAction (FreeGroup (Fin 2)) X ∧
      ¬ Group.IsVirtuallyNilpotent (MulAction.almostStabilizer (FreeGroup (Fin 2)) ε₀ x) := by
  obtain ⟨Y, _, _, hYnot⟩ := exists_not_hasBoundedFourOnePacking
  obtain ⟨y₀⟩ := ‹Nontrivial Y›.to_nonempty
  let S := Group.freeGroupFin2SymmGenSet
  have hS : Group.IsFiniteSymmGenSet S := Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet
  let c : ℝ := ε₀ / 2
  have hc : 0 < c := half_pos hε₀
  let _ : MetricSpace (FreeGroup (Fin 2)) := rescaledWordMetricSpace hS hc
  let act := prodLeftMulAction (FreeGroup (Fin 2)) Y
  let _ : MulAction (FreeGroup (Fin 2)) (FreeGroup (Fin 2) × Y) := act
  have hiso : IsIsometricSMul (FreeGroup (Fin 2)) (FreeGroup (Fin 2) × Y) :=
    ⟨fun g ↦ Isometry.of_dist_eq fun p q ↦ by
      change max (c * (Group.cayleyWordDist S (g * p.1) (g * q.1) : ℝ)) (dist p.2 q.2) =
        max (c * (Group.cayleyWordDist S p.1 q.1 : ℝ)) (dist p.2 q.2)
      rw [Group.cayleyWordDist_mul_left]⟩
  refine ⟨FreeGroup (Fin 2) × Y, inferInstance, act, hiso, (1, y₀), ?_, ?_, ?_⟩
  · intro K hpack
    refine hYnot K (hasBoundedFourOnePacking_iff.mpr fun y ↦ ?_)
    obtain ⟨F, hFfin, hFcard, hFcov⟩ := hasBoundedFourOnePacking_iff.mp hpack (1, y)
    refine ⟨Prod.snd '' F, hFfin.image Prod.snd,
      (Nat.cast_le.mpr (Set.ncard_image_le hFfin)).trans hFcard, fun z hz ↦ ?_⟩
    have hz4 : ((1 : FreeGroup (Fin 2)), z) ∈ closedBall ((1 : FreeGroup (Fin 2)), y) 4 := by
      rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact mem_closedBall.mp hz
    obtain ⟨p, hpF, hpz⟩ := Set.mem_iUnion₂.mp (hFcov hz4)
    refine Set.mem_iUnion₂.mpr ⟨p.2, ⟨p, hpF, rfl⟩, mem_closedBall.mpr ?_⟩
    have hpz' : dist ((1 : FreeGroup (Fin 2)), z) p ≤ 1 := mem_closedBall.mp hpz
    rw [Prod.dist_eq] at hpz'
    exact (le_max_right _ _).trans hpz'
  · refine MulAction.isMetricallyProperAction_iff_of_nonneg.mpr fun ⟨h, p⟩ {R} _ ↦ ?_
    let N : ℕ := ⌊R / c⌋₊
    refine ((Group.finite_cayleyBall hS.finite N).image fun u ↦ h * u⁻¹ * h⁻¹).subset fun g hg ↦ ?_
    have hle : c * (Group.cayleyWordDist S (g * h) h : ℝ) ≤ R := by
      have hg' : max (c * (Group.cayleyWordDist S (g * h) h : ℝ)) (dist p p) ≤ R := hg
      exact (le_max_left _ _).trans hg'
    have hlen_le : Group.cayleyWordLength S (h⁻¹ * g⁻¹ * h) ≤ N := by
      have hnat : (Group.cayleyWordLength S ((g * h)⁻¹ * h) : ℝ) ≤ R / c :=
        (le_div_iff₀' hc).mpr hle
      have hmul : (g * h)⁻¹ * h = h⁻¹ * g⁻¹ * h := by group
      rw [← hmul]
      exact Nat.le_floor hnat
    refine ⟨h⁻¹ * g⁻¹ * h, hS.cayleyWordLength_le_iff.mp hlen_le, by group⟩
  · have htop : MulAction.almostStabilizer (FreeGroup (Fin 2)) ε₀
        ((1 : FreeGroup (Fin 2)), y₀) = ⊤ := by
      refine top_unique
        (Group.closure_freeGroupFin2SymmGenSet ▸ Subgroup.closure_mono fun s hs ↦ ?_)
      rw [MulAction.mem_almostStabilizerGenSet_iff]
      change max (c * (Group.cayleyWordDist S (s * 1) 1 : ℝ)) (dist y₀ y₀) < ε₀
      rw [dist_self, mul_one, max_eq_left (by positivity)]
      have hlen1 : Group.cayleyWordDist S s 1 ≤ 1 := by
        rw [Group.cayleyWordDist_def, mul_one, hS.cayleyWordLength_inv,
          hS.cayleyWordLength_le_iff, Group.cayleyBall_one]
        exact hs
      have hle : c * (Group.cayleyWordDist S s 1 : ℝ) ≤ c * 1 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hlen1) hc.le
      dsimp [c] at hle ⊢
      linarith
    exact not_isVirtuallyNilpotent_of_almostStabilizer_eq_top htop
end MetricMargulisWitnessesAndCounterexamples
end Metric

end
