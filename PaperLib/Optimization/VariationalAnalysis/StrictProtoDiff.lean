module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Paratingent Cones, Clarke Regular Tangent Cones, and Strict Protodifferentiability

This module develops strict first-order variational geometry in real topological vector spaces and
normed spaces: Painlevé–Kuratowski upper and lower set limits (`pkLimsup`, `pkLiminf`),
paratingent and Clarke regular tangent cones (`paratingentConeAt`, `clarkeRegularTangentConeAt`),
strict graphical derivatives (`strictGraphicalDeriv`), strict protodifferentiability
(`IsStrictlyProtodifferentiableAt`), the linear-subspace and tangent-cone coincidence chain along
`𝓝[graph F] (x, y)`, and the finite-dimensional equivalence with strict Fréchet differentiability
`HasStrictFDerivAt F L x` for locally Lipschitz single-valued maps.

## Main declarations

- `VariationalAnalysis.pkLimsup`, `VariationalAnalysis.pkLiminf`,
  `VariationalAnalysis.isClosed_pkLimsup`, `VariationalAnalysis.isClosed_pkLiminf`,
  `VariationalAnalysis.mem_pkLimsup_nhdsWithin_iff_exists_seq`,
  `VariationalAnalysis.mem_pkLiminf_nhdsWithin_iff_forall_seq`,
  `VariationalAnalysis.paratingentConeAt`, `VariationalAnalysis.clarkeRegularTangentConeAt`,
  `VariationalAnalysis.pkLimsup_diffQuot_eq_paratingentConeAt`,
  `VariationalAnalysis.pkLiminf_diffQuot_eq_clarkeRegularTangentConeAt`,
  `VariationalAnalysis.isClosed_paratingentConeAt`,
  `VariationalAnalysis.isClosed_clarkeRegularTangentConeAt`,
  `VariationalAnalysis.neg_mem_paratingentConeAt`,
  `VariationalAnalysis.clarkeRegularTangentConeAt_subset_posTangentConeAt`,
  `VariationalAnalysis.posTangentConeAt_subset_paratingentConeAt`,
  `VariationalAnalysis.convex_clarkeRegularTangentConeAt`.
- `VariationalAnalysis.strictGraphicalDeriv`, `VariationalAnalysis.IsStrictlyProtodifferentiableAt`,
  `VariationalAnalysis.isStrictlyProtodifferentiableAt_iff_seq`,
  `VariationalAnalysis.isStrictlyProtodifferentiableAt_iff_paratingent_eq_clarkeRegular`,
  `VariationalAnalysis.posTangentConeSubmodule`,
  `VariationalAnalysis.tangentCone_chain_of_isStrictlyProtodifferentiableAt`,
  `VariationalAnalysis.isStrictlyProtodifferentiableAt_singleton_of_hasStrictFDerivAt`,
  `VariationalAnalysis.isStrictlyProtodifferentiableAt_singleton_iff_hasStrictFDerivAt`,
  `VariationalAnalysis.isStrictlyProtodifferentiableAt_sq_zero`,
  `VariationalAnalysis.not_isStrictlyProtodifferentiableAt_abs_zero`,
  `VariationalAnalysis.not_isStrictlyProtodifferentiableAt_Ici_zero`,
  `VariationalAnalysis.isStrictlyProtodifferentiableAt_diag_prod_zero`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace VariationalAnalysis

private lemma add_smul_inv_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℝ} (ht : t ≠ 0) (x y : E) : x + t • (t⁻¹ • (y - x)) = y := by
  rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]

private lemma inv_smul_add_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℝ} (ht : t ≠ 0) (x v : E) : t⁻¹ • (x + t • v - x) = v := by
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]

private lemma tendsto_add_smul_nhds {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {α : Type*} {l : Filter α}
    {y : α → E} {t : α → ℝ} {w : α → E} {x v : E}
    (hy : Tendsto y l (𝓝 x)) (ht : Tendsto t l (𝓝 (0 : ℝ))) (hw : Tendsto w l (𝓝 v)) :
    Tendsto (fun a ↦ y a + t a • w a) l (𝓝 x) := by simpa using hy.add (ht.smul hw)

private lemma mem_smul_diffQuot_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {y : E} {t : ℝ} (ht : t ≠ 0) {w : E} :
    w ∈ t⁻¹ • ((· - y) '' S) ↔ y + t • w ∈ S := by
  rw [Set.mem_smul_set]
  exact ⟨by rintro ⟨d, ⟨z, hzS, rfl⟩, rfl⟩; simpa [add_smul_inv_smul_sub ht y z] using hzS,
    fun h ↦ ⟨(fun x ↦ x - y) (y + t • w), ⟨y + t • w, h, rfl⟩, inv_smul_add_smul_sub ht y w⟩⟩

private lemma nonempty_translate_smul_inter_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {y : E} {t : ℝ} {V S : Set E} :
    ((y + ·) '' (t • V) ∩ S).Nonempty ↔ ∃ w ∈ V, y + t • w ∈ S :=
  ⟨fun ⟨_, ⟨_, ⟨w, hwV, rfl⟩, rfl⟩, hzS⟩ ↦ ⟨w, hwV, hzS⟩,
    fun ⟨w, hwV, hmem⟩ ↦ ⟨y + t • w, ⟨t • w, ⟨w, hwV, rfl⟩, rfl⟩, hmem⟩⟩

private lemma tendsto_of_antitone_basis {α : Type*} [TopologicalSpace α] {p : α}
    {U : ℕ → Set α} (hU : (𝓝 p).HasAntitoneBasis U) {a : ℕ → α} (ha : ∀ k, a k ∈ U k) :
    Tendsto a atTop (𝓝 p) :=
  (atTop_basis.tendsto_iff hU.toHasBasis).mpr
    fun m _ ↦ ⟨m, trivial, fun k hk ↦ hU.antitone hk (ha k)⟩

private lemma exists_max_nat_le {N : ℕ → ℕ} (hN : StrictMono N) {k : ℕ} (hk0 : N 0 ≤ k) :
    ∃ m : ℕ, N m ≤ k ∧ ∀ j : ℕ, N j ≤ k → j ≤ m := by
  let s : Finset ℕ := (Finset.range (k + 1)).filter (fun m ↦ N m ≤ k)
  have h0 : 0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hk0⟩
  obtain ⟨_, hm_le⟩ := Finset.mem_filter.mp (s.max'_mem ⟨0, h0⟩)
  exact ⟨s.max' ⟨0, h0⟩, hm_le, fun j hj ↦ Finset.le_max' s j
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN.id_le j |>.trans hj)), hj⟩)⟩

private lemma norm_inv_smul_sub_le {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {F : E → F'} (L : E →L[ℝ] F')
    {z : E} {t δ : ℝ} (ht : 0 < t) {u : E}
    (hbound : ‖F (z + t • u) - F z - L ((z + t • u) - z)‖ ≤ δ * ‖(z + t • u) - z‖) :
    ‖t⁻¹ • (F (z + t • u) - F z) - L u‖ ≤ δ * ‖u‖ := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hbound
  have hsub : t⁻¹ • (F (z + t • u) - F z - L (t • u)) = t⁻¹ • (F (z + t • u) - F z) - L u := by
    rw [smul_sub, map_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [← hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht.le)).trans_eq (by field_simp [ht.ne'])

/-! ### Painlevé–Kuratowski Set Limits -/

section PainleveKuratowski

variable {α E : Type*} [TopologicalSpace E]

/-- Painlevé–Kuratowski upper (outer) limit $\limsup_{a \to \mathcal{F}} S(a)$. -/
def pkLimsup (S : α → Set E) (ℱ : Filter α) : Set E :=
  {v | ∀ V ∈ 𝓝 v, ∃ᶠ a in ℱ, (V ∩ S a).Nonempty}

/-- Definitional unfolding of `VariationalAnalysis.pkLimsup`. -/
lemma pkLimsup_def (S : α → Set E) (ℱ : Filter α) :
    pkLimsup S ℱ = {v | ∀ V ∈ 𝓝 v, ∃ᶠ a in ℱ, (V ∩ S a).Nonempty} := rfl

/-- Membership characterization for `VariationalAnalysis.pkLimsup`. -/
@[simp, grind =]
lemma mem_pkLimsup_iff {S : α → Set E} {ℱ : Filter α} {v : E} :
    v ∈ pkLimsup S ℱ ↔ ∀ V ∈ 𝓝 v, ∃ᶠ a in ℱ, (V ∩ S a).Nonempty := Iff.rfl

/-- Painlevé–Kuratowski lower (inner) limit $\liminf_{a \to \mathcal{F}} S(a)$. -/
def pkLiminf (S : α → Set E) (ℱ : Filter α) : Set E :=
  {v | ∀ V ∈ 𝓝 v, ∀ᶠ a in ℱ, (V ∩ S a).Nonempty}

/-- Definitional unfolding of `VariationalAnalysis.pkLiminf`. -/
lemma pkLiminf_def (S : α → Set E) (ℱ : Filter α) :
    pkLiminf S ℱ = {v | ∀ V ∈ 𝓝 v, ∀ᶠ a in ℱ, (V ∩ S a).Nonempty} := rfl

/-- Membership characterization for `VariationalAnalysis.pkLiminf`. -/
@[simp, grind =]
lemma mem_pkLiminf_iff {S : α → Set E} {ℱ : Filter α} {v : E} :
    v ∈ pkLiminf S ℱ ↔ ∀ V ∈ 𝓝 v, ∀ᶠ a in ℱ, (V ∩ S a).Nonempty := Iff.rfl

/-- Along any nontrivial filter, `pkLiminf S ℱ ⊆ pkLimsup S ℱ`. -/
theorem pkLiminf_subset_pkLimsup (S : α → Set E) (ℱ : Filter α) [ℱ.NeBot] :
    pkLiminf S ℱ ⊆ pkLimsup S ℱ := fun _ hv V hV ↦ (hv V hV).frequently

/-- The Painlevé–Kuratowski upper limit `pkLimsup S ℱ` is always closed. -/
theorem isClosed_pkLimsup (S : α → Set E) (ℱ : Filter α) : IsClosed (pkLimsup S ℱ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro v hv
  rw [mem_compl_iff, mem_pkLimsup_iff] at hv; push Not at hv; rcases hv with ⟨V, hV, hev⟩
  refine mem_of_superset (interior_mem_nhds.mpr hV) fun v' hv' hmem ↦ ?_
  rcases ((hmem (interior V) (isOpen_interior.mem_nhds hv')).and_eventually hev).exists with
    ⟨_, ⟨x, hxV, hxS⟩, hemp⟩
  exact absurd ⟨x, interior_subset hxV, hxS⟩ (Set.not_nonempty_iff_eq_empty.mpr hemp)

/-- The Painlevé–Kuratowski lower limit `pkLiminf S ℱ` is always closed. -/
theorem isClosed_pkLiminf (S : α → Set E) (ℱ : Filter α) : IsClosed (pkLiminf S ℱ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro v hv
  rw [mem_compl_iff, mem_pkLiminf_iff] at hv; push Not at hv; rcases hv with ⟨V, hV, hfreq⟩
  refine mem_of_superset (interior_mem_nhds.mpr hV) fun v' hv' hmem ↦ ?_
  rcases (hfreq.and_eventually (hmem (interior V) (isOpen_interior.mem_nhds hv'))).exists with
    ⟨_, hemp, x, hxV, hxS⟩
  exact absurd ⟨x, interior_subset hxV, hxS⟩ (Set.not_nonempty_iff_eq_empty.mpr hemp)

/-- Sequential characterization of `pkLimsup S (𝓝[T] p)` in first-countable spaces. -/
theorem mem_pkLimsup_nhdsWithin_iff_exists_seq [TopologicalSpace α] [FirstCountableTopology α]
    [FirstCountableTopology E] {S : α → Set E} {T : Set α} {p : α} {v : E} :
    v ∈ pkLimsup S (𝓝[T] p) ↔
      ∃ (a : ℕ → α) (w : ℕ → E), (∀ k, a k ∈ T) ∧ Tendsto a atTop (𝓝 p) ∧
        (∀ k, w k ∈ S (a k)) ∧ Tendsto w atTop (𝓝 v) := by
  classical
  constructor
  · intro hv
    rcases exists_antitone_basis (𝓝 p) with ⟨Ua, hUa⟩
    rcases exists_antitone_basis (𝓝 v) with ⟨Vw, hVw⟩
    have hex : ∀ k : ℕ, ∃ a ∈ T ∩ Ua k, ∃ w ∈ Vw k ∩ S a, True := fun k ↦ by
      rcases ((hv (Vw k) (hVw.mem k)).and_eventually (inter_mem_nhdsWithin T (hUa.mem k))).exists
        with ⟨a, ⟨w, hwV, hwS⟩, haT, haU⟩
      exact ⟨a, ⟨haT, haU⟩, w, ⟨hwV, hwS⟩, trivial⟩
    choose a ha w hw _ using hex
    exact ⟨a, w, fun k ↦ (ha k).1, tendsto_of_antitone_basis hUa fun k ↦ (ha k).2,
      fun k ↦ (hw k).2, tendsto_of_antitone_basis hVw fun k ↦ (hw k).1⟩
  · rintro ⟨a, w, haT, ha_lim, hwS, hw_lim⟩ V hV; rw [Filter.frequently_iff]; intro A hA
    rcases mem_nhdsWithin.mp hA with ⟨U, hU_open, hpU, hUT⟩
    rcases ((ha_lim.eventually (hU_open.mem_nhds hpU)).and (hw_lim.eventually hV)).exists with
      ⟨k, hkU, hkV⟩
    exact ⟨a k, hUT ⟨hkU, haT k⟩, w k, hkV, hwS k⟩

/-- Sequential characterization of `pkLiminf S (𝓝[T] p)` in first-countable spaces when `S q` is
nonempty on `T`. -/
theorem mem_pkLiminf_nhdsWithin_iff_forall_seq [TopologicalSpace α] [FirstCountableTopology α]
    [FirstCountableTopology E] {S : α → Set E} {T : Set α} {p : α} {v : E}
    (hne : ∀ q ∈ T, (S q).Nonempty) :
    v ∈ pkLiminf S (𝓝[T] p) ↔
      ∀ a : ℕ → α, (∀ k, a k ∈ T) → Tendsto a atTop (𝓝 p) →
        ∃ w : ℕ → E, (∀ k, w k ∈ S (a k)) ∧ Tendsto w atTop (𝓝 v) := by
  classical
  constructor
  · intro hv a haT ha_lim
    have ha_within :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_lim (.of_forall haT)
    rcases exists_antitone_basis (𝓝 v) with ⟨Vw, hVw⟩
    choose N₀ hN₀ using fun m : ℕ ↦
      eventually_atTop.mp (ha_within.eventually (hv (Vw m) (hVw.mem m)))
    let N : ℕ → ℕ := Nat.rec (N₀ 0) (fun m prev ↦ max (prev + 1) (N₀ (m + 1)))
    have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun m ↦
      (Nat.lt_succ_self (N m)).trans_le (le_max_left _ _)
    have hN_ge : ∀ m, N₀ m ≤ N m := Nat.rec le_rfl fun m _ ↦ le_max_right _ _
    have hex_w : ∀ k : ℕ, ∃ w : E, w ∈ S (a k) ∧ ∀ m : ℕ, N m ≤ k → w ∈ Vw m := fun k ↦ by
      by_cases hk0 : k < N 0
      · rcases hne (a k) (haT k) with ⟨w₀, hw₀⟩
        exact ⟨w₀, hw₀, fun m hm ↦ absurd (hm.trans' (hN_mono.monotone (Nat.zero_le m)))
          (not_le_of_gt hk0)⟩
      · rcases exists_max_nat_le hN_mono (not_lt.mp hk0) with ⟨m, hm_le, hm_max⟩
        rcases hN₀ m k ((hN_ge m).trans hm_le) with ⟨w₀, hw₀V, hw₀S⟩
        exact ⟨w₀, hw₀S, fun j hj ↦ hVw.antitone (hm_max j hj) hw₀V⟩
    choose w hwS hwV using hex_w
    exact ⟨w, hwS, (atTop_basis.tendsto_iff hVw.toHasBasis).mpr
      fun m _ ↦ ⟨N m, trivial, fun k hk ↦ hwV k m hk⟩⟩
  · intro hseq; by_contra hnot; rw [mem_pkLiminf_iff] at hnot; push Not at hnot
    rcases hnot with ⟨V, hV, hnot_ev⟩; rcases exists_antitone_basis (𝓝 p) with ⟨Ua, hUa⟩
    choose a hemp ha using fun k : ℕ ↦
      (hnot_ev.and_eventually (inter_mem_nhdsWithin T (hUa.mem k))).exists
    rcases hseq a (fun k ↦ (ha k).1) (tendsto_of_antitone_basis hUa fun k ↦ (ha k).2) with
      ⟨w, hwS, hw_lim⟩
    rcases (hw_lim.eventually hV).exists with ⟨k, hkV⟩
    exact absurd ⟨w k, hkV, hwS k⟩ (Set.not_nonempty_iff_eq_empty.mpr (hemp k))

end PainleveKuratowski

/-! ### Paratingent and Clarke Regular Tangent Cones -/

section Cones

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The paratingent tangent cone to `S : Set E` at `x : E`. -/
def paratingentConeAt (S : Set E) (x : E) : Set E :=
  {v | ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 v, ∀ δ > (0 : ℝ),
    ∃ y ∈ S ∩ U, ∃ t ∈ Set.Ioo (0 : ℝ) δ, ∃ w ∈ V, y + t • w ∈ S}

/-- Definitional unfolding of `VariationalAnalysis.paratingentConeAt`. -/
lemma paratingentConeAt_def (S : Set E) (x : E) : paratingentConeAt S x =
    {v | ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 v, ∀ δ > (0 : ℝ),
      ∃ y ∈ S ∩ U, ∃ t ∈ Set.Ioo (0 : ℝ) δ, ∃ w ∈ V, y + t • w ∈ S} := rfl

/-- Membership characterization for `VariationalAnalysis.paratingentConeAt`. -/
@[simp, grind =]
lemma mem_paratingentConeAt_iff {S : Set E} {x v : E} : v ∈ paratingentConeAt S x ↔
    ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 v, ∀ δ > (0 : ℝ),
      ∃ y ∈ S ∩ U, ∃ t ∈ Set.Ioo (0 : ℝ) δ, ∃ w ∈ V, y + t • w ∈ S := Iff.rfl

/-- The Clarke regular tangent cone to `S : Set E` at `x : E`. -/
def clarkeRegularTangentConeAt (S : Set E) (x : E) : Set E :=
  {v | ∀ V ∈ 𝓝 v, ∃ U ∈ 𝓝 x, ∃ δ > (0 : ℝ),
    ∀ y ∈ S ∩ U, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ((y + ·) '' (t • V) ∩ S).Nonempty}

/-- Definitional unfolding of `VariationalAnalysis.clarkeRegularTangentConeAt`. -/
lemma clarkeRegularTangentConeAt_def (S : Set E) (x : E) : clarkeRegularTangentConeAt S x =
    {v | ∀ V ∈ 𝓝 v, ∃ U ∈ 𝓝 x, ∃ δ > (0 : ℝ),
      ∀ y ∈ S ∩ U, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ((y + ·) '' (t • V) ∩ S).Nonempty} := rfl

/-- Membership characterization for `VariationalAnalysis.clarkeRegularTangentConeAt`. -/
@[simp, grind =]
lemma mem_clarkeRegularTangentConeAt_iff {S : Set E} {x v : E} :
    v ∈ clarkeRegularTangentConeAt S x ↔ ∀ V ∈ 𝓝 v, ∃ U ∈ 𝓝 x, ∃ δ > (0 : ℝ),
      ∀ y ∈ S ∩ U, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ((y + ·) '' (t • V) ∩ S).Nonempty := Iff.rfl

/-- Existential witness formulation of `VariationalAnalysis.clarkeRegularTangentConeAt`. -/
lemma mem_clarkeRegularTangentConeAt_iff_exists {S : Set E} {x v : E} :
    v ∈ clarkeRegularTangentConeAt S x ↔ ∀ V ∈ 𝓝 v, ∃ U ∈ 𝓝 x, ∃ δ > (0 : ℝ),
      ∀ y ∈ S ∩ U, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∃ w ∈ V, y + t • w ∈ S := by
  simp only [mem_clarkeRegularTangentConeAt_iff, nonempty_translate_smul_inter_iff]

/-- Difference-quotient PK upper limit representation of `paratingentConeAt S x`. -/
theorem pkLimsup_diffQuot_eq_paratingentConeAt (S : Set E) (x : E) :
    pkLimsup (fun p : E × ℝ ↦ p.2⁻¹ • ((· - p.1) '' S)) ((𝓝[S] x) ×ˢ (𝓝[>] (0 : ℝ))) =
      paratingentConeAt S x := by
  ext v; rw [mem_pkLimsup_iff, mem_paratingentConeAt_iff]
  constructor
  · intro h U hU V hV δ hδ
    have hfreq := h V hV; rw [Filter.Frequently, Filter.eventually_prod_iff] at hfreq
    push Not at hfreq
    rcases hfreq (· ∈ S ∩ U) (inter_mem_nhdsWithin S hU)
      (· ∈ Set.Ioo 0 δ) (Ioo_mem_nhdsGT hδ) with ⟨y, hy, t, ht, w, hwV, hmem⟩
    exact ⟨y, hy, t, ht, w, hwV, (mem_smul_diffQuot_iff ht.1.ne').mp hmem⟩
  · intro h V hV; rw [Filter.Frequently, Filter.eventually_prod_iff]; push Not; intro A₁ hA₁ A₂ hA₂
    rcases mem_nhdsWithin.mp hA₁ with ⟨U, hU_open, hxU, hUS⟩
    rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hA₂ with ⟨δ, hδ, hIoo⟩
    rcases h U (hU_open.mem_nhds hxU) V hV δ hδ with ⟨y, ⟨hyS, hyU⟩, t, ht, w, hwV, hmem⟩
    exact ⟨y, hUS ⟨hyU, hyS⟩, t, hIoo ht, w, hwV, (mem_smul_diffQuot_iff ht.1.ne').mpr hmem⟩

/-- Difference-quotient PK lower limit representation of `clarkeRegularTangentConeAt S x`. -/
theorem pkLiminf_diffQuot_eq_clarkeRegularTangentConeAt (S : Set E) (x : E) :
    pkLiminf (fun p : E × ℝ ↦ p.2⁻¹ • ((· - p.1) '' S)) ((𝓝[S] x) ×ˢ (𝓝[>] (0 : ℝ))) =
      clarkeRegularTangentConeAt S x := by
  ext v; rw [mem_pkLiminf_iff, mem_clarkeRegularTangentConeAt_iff_exists]
  refine forall_congr' fun V ↦ forall_congr' fun _ ↦ ?_; rw [Filter.eventually_prod_iff]
  constructor
  · rintro ⟨A₁, hA₁, A₂, hA₂, h⟩
    rcases mem_nhdsWithin.mp hA₁ with ⟨U, hU_open, hxU, hUS⟩
    rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hA₂ with ⟨δ, hδ, hIoo⟩
    refine ⟨U, hU_open.mem_nhds hxU, δ, hδ, fun y ⟨hyS, hyU⟩ t ht ↦ ?_⟩
    rcases h (hUS ⟨hyU, hyS⟩) (hIoo ht) with ⟨w, hwV, hmem⟩
    exact ⟨w, hwV, (mem_smul_diffQuot_iff ht.1.ne').mp hmem⟩
  · rintro ⟨U, hU, δ, hδ, h⟩
    refine ⟨(· ∈ S ∩ U), inter_mem_nhdsWithin S hU, (· ∈ Set.Ioo 0 δ), Ioo_mem_nhdsGT hδ,
      fun {y} hy {t} ht ↦ ?_⟩
    rcases h y hy t ht with ⟨w, hwV, hmem⟩
    exact ⟨w, hwV, (mem_smul_diffQuot_iff ht.1.ne').mpr hmem⟩

/-- The paratingent tangent cone `paratingentConeAt S x` is always closed. -/
theorem isClosed_paratingentConeAt (S : Set E) (x : E) : IsClosed (paratingentConeAt S x) := by
  rw [← pkLimsup_diffQuot_eq_paratingentConeAt]; exact isClosed_pkLimsup _ _

/-- The Clarke regular tangent cone `clarkeRegularTangentConeAt S x` is always closed. -/
theorem isClosed_clarkeRegularTangentConeAt (S : Set E) (x : E) :
    IsClosed (clarkeRegularTangentConeAt S x) := by
  rw [← pkLiminf_diffQuot_eq_clarkeRegularTangentConeAt]; exact isClosed_pkLiminf _ _

/-- The zero vector belongs to `clarkeRegularTangentConeAt S x`. -/
theorem zero_mem_clarkeRegularTangentConeAt (S : Set E) (x : E) :
    (0 : E) ∈ clarkeRegularTangentConeAt S x :=
  mem_clarkeRegularTangentConeAt_iff_exists.mpr fun _ hV ↦
    ⟨Set.univ, Filter.univ_mem, 1, one_pos, fun y ⟨hyS, _⟩ _ _ ↦
      ⟨0, mem_of_mem_nhds hV, by simpa using hyS⟩⟩

/-- If `x ∈ closure S`, then `0 ∈ paratingentConeAt S x`. -/
theorem zero_mem_paratingentConeAt_of_mem_closure {S : Set E} {x : E} (hx : x ∈ closure S) :
    (0 : E) ∈ paratingentConeAt S x := by
  rw [mem_paratingentConeAt_iff]; intro U hU V hV δ hδ
  rcases mem_closure_iff_nhds.mp hx U hU with ⟨y, hyU, hyS⟩
  exact ⟨y, ⟨hyS, hyU⟩, δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, 0, mem_of_mem_nhds hV,
    by simpa using hyS⟩

/-- If `x ∈ S`, then `0 ∈ paratingentConeAt S x`. -/
theorem zero_mem_paratingentConeAt_of_mem {S : Set E} {x : E} (hx : x ∈ S) :
    (0 : E) ∈ paratingentConeAt S x := zero_mem_paratingentConeAt_of_mem_closure (subset_closure hx)

/-- Antipodal symmetry: `v ∈ paratingentConeAt S x → -v ∈ paratingentConeAt S x`. -/
theorem neg_mem_paratingentConeAt [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Set E} {x v : E} (hv : v ∈ paratingentConeAt S x) : -v ∈ paratingentConeAt S x := by
  rw [mem_paratingentConeAt_iff] at hv ⊢; intro U hU V hV δ hδ
  rcases Filter.mem_prod_iff.mp (by rw [← nhds_prod_eq]; exact
      continuous_add.continuousAt.preimage_mem_nhds (by simpa using hU) :
      (fun p : E × E ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 x ×ˢ 𝓝 (0 : E)) with ⟨U₁, hU₁, W₀, hW₀, hadd_sub⟩
  rcases Filter.mem_prod_iff.mp (by rw [← nhds_prod_eq]; exact
      continuous_smul.continuousAt.preimage_mem_nhds (by simpa using hW₀) :
      (fun p : ℝ × E ↦ p.1 • p.2) ⁻¹' W₀ ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝 v) with ⟨A₁, hA₁, V₁, hV₁, hsmul_sub⟩
  rcases Metric.mem_nhds_iff.mp hA₁ with ⟨δ₁, hδ₁, hball₁⟩
  rcases hv U₁ hU₁ (V₁ ∩ (fun z : E ↦ -z) ⁻¹' V) (Filter.inter_mem hV₁
      (continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hV)))
      (min δ δ₁) (lt_min hδ hδ₁) with ⟨y, ⟨hyS, hyU₁⟩, t, ht, w, ⟨hwV₁, hwV⟩, hy'S⟩
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]
    exact ht.2.trans_le (min_le_right _ _)
  exact ⟨y + t • w,
    ⟨hy'S, hadd_sub (Set.mk_mem_prod hyU₁ (hsmul_sub (Set.mk_mem_prod (hball₁ ht_ball) hwV₁)))⟩,
    t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, -w, hwV, by simpa [smul_neg, add_assoc] using hyS⟩

private lemma smul_mem_paratingentConeAt_pos [ContinuousSMul ℝ E]
    {S : Set E} {x v : E} (hv : v ∈ paratingentConeAt S x) {c : ℝ} (hc : 0 < c) :
    c • v ∈ paratingentConeAt S x := by
  rw [mem_paratingentConeAt_iff] at hv ⊢; intro U hU V hV δ hδ
  rcases hv U hU ((fun w : E ↦ c • w) ⁻¹' V)
      ((continuous_const_smul c).continuousAt.preimage_mem_nhds hV) (δ * c) (mul_pos hδ hc) with
    ⟨y, hy, t, ht, w, hw, hy'⟩
  refine ⟨y, hy, c⁻¹ * t, ⟨mul_pos (inv_pos.mpr hc) ht.1, (inv_mul_lt_iff₀ hc).mpr
    (mul_comm c δ ▸ ht.2)⟩, c • w, hw, ?_⟩
  rw [smul_smul, mul_right_comm c⁻¹ t c, inv_mul_cancel₀ hc.ne', one_mul]; exact hy'

/-- Full real homogeneity: `v ∈ paratingentConeAt S x → c • v ∈ paratingentConeAt S x`. -/
theorem smul_mem_paratingentConeAt [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Set E} {x v : E} (hv : v ∈ paratingentConeAt S x) (c : ℝ) :
    c • v ∈ paratingentConeAt S x := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [show c • v = (-c) • (-v) by rw [neg_smul, smul_neg, neg_neg]]
    exact smul_mem_paratingentConeAt_pos (neg_mem_paratingentConeAt hv) (neg_pos.mpr hc)
  · rw [zero_smul, mem_paratingentConeAt_iff]; intro U hU V hV δ hδ
    rcases (mem_paratingentConeAt_iff.mp hv) U hU Set.univ Filter.univ_mem δ hδ with
      ⟨y, hy, t, ht, _, _, _⟩
    exact ⟨y, hy, t, ht, 0, mem_of_mem_nhds hV, by simpa using hy.1⟩
  · exact smul_mem_paratingentConeAt_pos hv hc

/-- Inclusion `posTangentConeAt S x ⊆ paratingentConeAt S x`. -/
theorem posTangentConeAt_subset_paratingentConeAt [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (S : Set E) (x : E) : posTangentConeAt S x ⊆ paratingentConeAt S x := by
  intro v hv; rw [mem_paratingentConeAt_iff]; intro U hU V hV δ hδ
  by_cases h0V : (0 : E) ∈ V
  · rcases mem_closure_iff_nhds.mp (mem_closure_of_nonempty_tangentConeAt ⟨v, hv⟩) U hU with
      ⟨y, hyU, hyS⟩
    exact ⟨y, ⟨hyS, hyU⟩, δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, 0, h0V, by simpa using hyS⟩
  · rcases Filter.mem_prod_iff.mp (by rw [← nhds_prod_eq]; exact
        continuous_sub.continuousAt.preimage_mem_nhds (by simpa using hV) :
        (fun p : E × E ↦ p.1 - p.2) ⁻¹' V ∈ 𝓝 v ×ˢ 𝓝 (0 : E)) with ⟨V₁, hV₁, W₁, hW₁, hsub_mem⟩
    have hdisj : Disjoint V₁ W₁ := Set.disjoint_left.mpr fun z (hzV : z ∈ V₁) (hzW : z ∈ W₁) ↦
      h0V (by simpa using hsub_mem (Set.mk_mem_prod hzV hzW))
    rcases Filter.mem_prod_iff.mp (by rw [← nhds_prod_eq]; exact
        continuous_add.continuousAt.preimage_mem_nhds (by simpa using hU) :
        (fun p : E × E ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 x ×ˢ 𝓝 (0 : E)) with ⟨U₁, hU₁, W₂, hW₂, hadd_mem⟩
    rcases generalized_tube_lemma isCompact_Icc isCompact_singleton
        (isOpen_interior.preimage continuous_smul)
        (fun p hp ↦ by
          rcases hp with ⟨_, hz⟩; rw [Set.mem_singleton_iff] at hz
          change p.1 • p.2 ∈ interior W₁
          rw [hz, smul_zero]; exact mem_interior_iff_mem_nhds.mpr hW₁ :
          Set.Icc (0 : ℝ) δ⁻¹ ×ˢ ({(0 : E)} : Set E) ⊆
            {p : ℝ × E | p.1 • p.2 ∈ interior W₁}) with
      ⟨A, W₃, _, hW₃_open, hIcc_A, h0_W₃, hAW₃⟩
    rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, _, c, d, hd₀, hds, hcd⟩
    rcases ((hd₀.eventually (Filter.inter_mem hW₂ (hW₃_open.mem_nhds (h0_W₃ rfl)))).and
      (hds.and (hcd.eventually hV₁))).exists with ⟨n₀, ⟨_, hdn₀_W₃⟩, hxn₀S, hcn₀V₁⟩
    have hcn₀_gt : δ⁻¹ < (c n₀ : ℝ) := by
      by_contra hle; push Not at hle
      exact (Set.disjoint_left.mp hdisj hcn₀V₁) (interior_subset
        (hAW₃ (Set.mk_mem_prod (hIcc_A ⟨(c n₀).coe_nonneg, hle⟩) hdn₀_W₃)))
    have hr₀_pos : (0 : ℝ) < (c n₀ : ℝ) := (inv_nonneg.mpr hδ.le).trans_lt hcn₀_gt
    set r₀ : ℝ := (c n₀ : ℝ)
    rcases ((hd₀.eventually (Filter.inter_mem hW₂ ((continuous_const_smul
        r₀).continuousAt.preimage_mem_nhds (by simpa using hW₁)))).and hds).exists with
      ⟨m, ⟨hdm_W₂, hdm_W₄⟩, hxmS⟩
    refine ⟨x + d m, ⟨hxmS, hadd_mem (Set.mk_mem_prod (mem_of_mem_nhds hU₁) hdm_W₂)⟩,
      r₀⁻¹, ⟨inv_pos.mpr hr₀_pos, inv_lt_of_inv_lt₀ hδ hcn₀_gt⟩,
      r₀ • d n₀ - r₀ • d m, hsub_mem (Set.mk_mem_prod hcn₀V₁ hdm_W₄), ?_⟩
    rw [show (x + d m) + r₀⁻¹ • (r₀ • d n₀ - r₀ • d m) = x + d n₀ by
      rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hr₀_pos.ne', one_smul, one_smul]; abel]
    exact hxn₀S

/-- Inclusion `clarkeRegularTangentConeAt S x ⊆ posTangentConeAt S x` when `x ∈ S`. -/
theorem clarkeRegularTangentConeAt_subset_posTangentConeAt [ContinuousSMul ℝ E]
    {S : Set E} {x : E} (hx : x ∈ S) : clarkeRegularTangentConeAt S x ⊆ posTangentConeAt S x := by
  intro v hv; rw [mem_clarkeRegularTangentConeAt_iff_exists] at hv
  rw [posTangentConeAt, tangentConeAt_def, Set.mem_ofPred_eq, clusterPt_iff_nonempty]
  intro V hV M hM
  rcases Filter.mem_smul.mp hM with ⟨A, hA, B, hB, hAB⟩; rw [Filter.mem_top] at hA
  rcases mem_nhdsWithin.mp hB with ⟨B₀, hB₀_open, h0B₀, hB₀_sub⟩
  rcases Filter.mem_prod_iff.mp (by rw [← nhds_prod_eq]; exact
      continuous_smul.continuousAt.preimage_mem_nhds (by simpa using hB₀_open.mem_nhds h0B₀) :
      (fun p : ℝ × E ↦ p.1 • p.2) ⁻¹' B₀ ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝 v) with ⟨A₁, hA₁, V₁, hV₁, hsmul_sub⟩
  rcases Metric.mem_nhds_iff.mp hA₁ with ⟨δ₁, hδ₁, hball₁⟩
  rcases hv (V ∩ V₁) (Filter.inter_mem hV hV₁) with ⟨U, hU, δ, hδ, hstep⟩
  set t : ℝ := min (δ / 2) (δ₁ / 2); have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hδ₁)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ₁)
  rcases hstep x ⟨hx, mem_of_mem_nhds hU⟩ t
      ⟨ht_pos, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩ with ⟨w, ⟨hwV, hwV₁⟩, hxwS⟩
  have hmem_M : (⟨t⁻¹, inv_nonneg.mpr ht_pos.le⟩ : ℝ≥0) • (t • w) ∈ M :=
    hAB (Set.smul_mem_smul (hA ▸ Set.mem_univ _)
      (hB₀_sub ⟨hsmul_sub (Set.mk_mem_prod (hball₁ ht_ball) hwV₁), by simpa using hxwS⟩))
  have hsmul_eq : (⟨t⁻¹, inv_nonneg.mpr ht_pos.le⟩ : ℝ≥0) • (t • w) = w := by
    change t⁻¹ • (t • w) = w; rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
  exact ⟨w, hwV, hsmul_eq ▸ hmem_M⟩

/-- Inclusion `clarkeRegularTangentConeAt S x ⊆ paratingentConeAt S x` when `x ∈ S`. -/
theorem clarkeRegularTangentConeAt_subset_paratingentConeAt
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {S : Set E} {x : E} (hx : x ∈ S) :
    clarkeRegularTangentConeAt S x ⊆ paratingentConeAt S x :=
  (clarkeRegularTangentConeAt_subset_posTangentConeAt hx).trans
    (posTangentConeAt_subset_paratingentConeAt S x)

end Topological
section FirstCountable

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [FirstCountableTopology E]

/-- Sequential characterization of `paratingentConeAt S x` in first-countable spaces. -/
theorem mem_paratingentConeAt_iff_exists_seq {S : Set E} {x v : E} :
    v ∈ paratingentConeAt S x ↔
      ∃ (y : ℕ → E) (t : ℕ → ℝ) (w : ℕ → E),
        (∀ k, y k ∈ S) ∧ Tendsto y atTop (𝓝 x) ∧
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto w atTop (𝓝 v) ∧ ∀ k, y k + t k • w k ∈ S := by
  classical
  constructor
  · intro hv; rw [mem_paratingentConeAt_iff] at hv
    rcases exists_antitone_basis (𝓝 x) with ⟨Ux, hUx⟩
    rcases exists_antitone_basis (𝓝 v) with ⟨Vv, hVv⟩
    choose y hy t ht w hw hy' using fun k : ℕ ↦
      hv (Ux k) (hUx.mem k) (Vv k) (hVv.mem k) (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨y, t, w, fun k ↦ (hy k).1, tendsto_of_antitone_basis hUx fun k ↦ (hy k).2,
      fun k ↦ (ht k).1, squeeze_zero (fun k ↦ (ht k).1.le) (fun k ↦ (ht k).2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat,
      tendsto_of_antitone_basis hVv hw, hy'⟩
  · rintro ⟨y, t, w, hyS, hy_lim, ht_pos, ht_lim, hw_lim, hy'S⟩
    rw [mem_paratingentConeAt_iff]; intro U hU V hV δ hδ
    rcases ((hy_lim.eventually hU).and
      ((ht_lim.eventually (Iio_mem_nhds hδ)).and (hw_lim.eventually hV))).exists with
      ⟨k, hkU, hkt, hkV⟩
    exact ⟨y k, ⟨hyS k, hkU⟩, t k, ⟨ht_pos k, hkt⟩, w k, hkV, hy'S k⟩

/-- Sequential characterization of `clarkeRegularTangentConeAt S x` in first-countable spaces. -/
theorem mem_clarkeRegularTangentConeAt_iff_forall_seq {S : Set E} {x v : E} :
    v ∈ clarkeRegularTangentConeAt S x ↔
      ∀ (y : ℕ → E) (t : ℕ → ℝ),
        (∀ k, y k ∈ S) → Tendsto y atTop (𝓝 x) →
        (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
        ∃ w : ℕ → E, Tendsto w atTop (𝓝 v) ∧ ∀ k, y k + t k • w k ∈ S := by
  classical
  constructor
  · intro hv y t hyS hy_lim ht_pos ht_lim
    rw [mem_clarkeRegularTangentConeAt_iff_exists] at hv
    rcases exists_antitone_basis (𝓝 v) with ⟨Vv, hVv⟩
    choose U hU δ hδ hstep using fun m : ℕ ↦ hv (Vv m) (hVv.mem m)
    choose N₀ hN₀ using fun m : ℕ ↦
      eventually_atTop.mp ((hy_lim.eventually (hU m)).and (ht_lim.eventually (Iio_mem_nhds (hδ m))))
    let N : ℕ → ℕ := Nat.rec (N₀ 0) (fun m prev ↦ max (prev + 1) (N₀ (m + 1)))
    have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun m ↦
      (Nat.lt_succ_self (N m)).trans_le (le_max_left _ _)
    have hN_ge : ∀ m, N₀ m ≤ N m := Nat.rec le_rfl fun m _ ↦ le_max_right _ _
    have hex_w : ∀ k : ℕ, ∃ w : E, y k + t k • w ∈ S ∧ ∀ m : ℕ, N m ≤ k → w ∈ Vv m := fun k ↦ by
      by_cases hk0 : k < N 0
      · exact ⟨0, by simpa using hyS k, fun m hm ↦
          absurd (hm.trans' (hN_mono.monotone (Nat.zero_le m))) (not_le_of_gt hk0)⟩
      · rcases exists_max_nat_le hN_mono (not_lt.mp hk0) with ⟨m, hm_le, hm_max⟩
        rcases hN₀ m k ((hN_ge m).trans hm_le) with ⟨hyU, htδ⟩
        rcases hstep m (y k) ⟨hyS k, hyU⟩ (t k) ⟨ht_pos k, htδ⟩ with ⟨w₀, hw₀V, hw₀S⟩
        exact ⟨w₀, hw₀S, fun j hj ↦ hVv.antitone (hm_max j hj) hw₀V⟩
    choose w hwS hwV using hex_w
    exact ⟨w, (atTop_basis.tendsto_iff hVv.toHasBasis).mpr
      fun m _ ↦ ⟨N m, trivial, fun k hk ↦ hwV k m hk⟩, hwS⟩
  · intro hseq; by_contra hnot; rw [mem_clarkeRegularTangentConeAt_iff_exists] at hnot
    push Not at hnot; rcases hnot with ⟨V, hV, hno⟩
    rcases exists_antitone_basis (𝓝 x) with ⟨Ux, hUx⟩
    choose y hy t ht hbad using fun k : ℕ ↦
      hno (Ux k) (hUx.mem k) (1 / ((k : ℝ) + 1)) (by positivity)
    rcases hseq y t (fun k ↦ (hy k).1) (tendsto_of_antitone_basis hUx fun k ↦ (hy k).2)
        (fun k ↦ (ht k).1) (squeeze_zero (fun k ↦ (ht k).1.le) (fun k ↦ (ht k).2.le)
          tendsto_one_div_add_atTop_nhds_zero_nat) with ⟨w, hw_lim, hwS⟩
    rcases (hw_lim.eventually hV).exists with ⟨k, hkV⟩
    exact hbad k (w k) hkV (hwS k)

/-- Additivity of the Clarke regular tangent cone (proved via sequences). -/
theorem add_mem_clarkeRegularTangentConeAt [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S : Set E} {x u v : E}
    (hu : u ∈ clarkeRegularTangentConeAt S x) (hv : v ∈ clarkeRegularTangentConeAt S x) :
    u + v ∈ clarkeRegularTangentConeAt S x := by
  rw [mem_clarkeRegularTangentConeAt_iff_forall_seq] at hu hv ⊢
  intro y t hyS hy_lim ht_pos ht_lim
  rcases hu y t hyS hy_lim ht_pos ht_lim with ⟨w₁, hw₁_lim, hw₁S⟩
  rcases hv (fun k ↦ y k + t k • w₁ k) t hw₁S (tendsto_add_smul_nhds hy_lim ht_lim hw₁_lim)
    ht_pos ht_lim with ⟨w₂, hw₂_lim, hw₂S⟩
  exact ⟨fun k ↦ w₁ k + w₂ k, hw₁_lim.add hw₂_lim,
    fun k ↦ by simpa [smul_add, add_assoc] using hw₂S k⟩

/-- Positive homogeneity of the Clarke regular tangent cone (proved via sequences). -/
theorem smul_mem_clarkeRegularTangentConeAt [ContinuousSMul ℝ E] {S : Set E} {x v : E}
    (hv : v ∈ clarkeRegularTangentConeAt S x) {c : ℝ} (hc : 0 ≤ c) :
    c • v ∈ clarkeRegularTangentConeAt S x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [zero_smul]; exact zero_mem_clarkeRegularTangentConeAt S x
  · rw [mem_clarkeRegularTangentConeAt_iff_forall_seq] at hv ⊢
    intro y t hyS hy_lim ht_pos ht_lim
    rcases hv y (fun k ↦ c * t k) hyS hy_lim (fun k ↦ mul_pos hcpos (ht_pos k))
        (by simpa using tendsto_const_nhds.mul ht_lim) with ⟨w, hw_lim, hwS⟩
    exact ⟨fun k ↦ c • w k, tendsto_const_nhds.smul hw_lim, fun k ↦ by
      simpa [smul_smul, mul_comm] using hwS k⟩

/-- Convexity of the Clarke regular tangent cone (proved via sequences). -/
theorem convex_clarkeRegularTangentConeAt [ContinuousAdd E] [ContinuousSMul ℝ E]
    (S : Set E) (x : E) : Convex ℝ (clarkeRegularTangentConeAt S x) :=
  convex_iff_add_mem.mpr fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_clarkeRegularTangentConeAt
      (smul_mem_clarkeRegularTangentConeAt hu ha) (smul_mem_clarkeRegularTangentConeAt hv hb)

end FirstCountable

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Metric-ball characterization of `paratingentConeAt S x` in seminormed spaces. -/
theorem mem_paratingentConeAt_iff_ball {S : Set E} {x v : E} :
    v ∈ paratingentConeAt S x ↔ ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ y ∈ S ∩ Metric.ball x δ, ∃ t ∈ Set.Ioo (0 : ℝ) δ,
        ∃ w ∈ Metric.ball v ε, y + t • w ∈ S := by
  rw [mem_paratingentConeAt_iff]
  refine ⟨fun h ε hε δ hδ ↦ h _ (Metric.ball_mem_nhds x hδ) _ (Metric.ball_mem_nhds v hε) δ hδ,
    fun h U hU V hV δ hδ ↦ ?_⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨r₁, hr₁, hball₁⟩
  rcases Metric.mem_nhds_iff.mp hV with ⟨r₂, hr₂, hball₂⟩
  rcases h r₂ hr₂ (min δ r₁) (lt_min hδ hr₁) with ⟨y, ⟨hyS, hy_ball⟩, t, ht, w, hw_ball, hy'S⟩
  exact ⟨y, ⟨hyS, hball₁ (Metric.ball_subset_ball (min_le_right _ _) hy_ball)⟩,
    t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, w, hball₂ hw_ball, hy'S⟩

/-- Metric-ball characterization of `clarkeRegularTangentConeAt S x` in seminormed spaces. -/
theorem mem_clarkeRegularTangentConeAt_iff_ball {S : Set E} {x v : E} :
    v ∈ clarkeRegularTangentConeAt S x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ y ∈ S ∩ Metric.ball x δ, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        ∃ w ∈ Metric.ball v ε, y + t • w ∈ S := by
  rw [mem_clarkeRegularTangentConeAt_iff_exists]
  constructor
  · intro h ε hε
    rcases h (Metric.ball v ε) (Metric.ball_mem_nhds v hε) with ⟨U, hU, δ₁, hδ₁, hstep⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
    exact ⟨min δ₁ r, lt_min hδ₁ hr, fun y ⟨hyS, hy_ball⟩ t ht ↦
      hstep y ⟨hyS, hball (Metric.ball_subset_ball (min_le_right _ _) hy_ball)⟩
        t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
  · intro h V hV; rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
    rcases h ε hε with ⟨δ, hδ, hstep⟩
    refine ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ, δ, hδ, fun y hy t ht ↦ ?_⟩
    rcases hstep y hy t ht with ⟨w, hw, hy'⟩; exact ⟨w, hball hw, hy'⟩

end Seminormed

end Cones

/-! ### Strict Graphical Derivative and Strict Proto-Differentiability -/

section StrictProtoDiff

section StrictGraphicalDeriv

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The strict (paratingent) graphical derivative `D_* F(x | y)(u)`. -/
def strictGraphicalDeriv (F : X → Set Y) (x : X) (y : Y) (u : X) : Set Y :=
  {v | (u, v) ∈ paratingentConeAt (SetValuedMap.graph F) (x, y)}

/-- Definitional unfolding of `VariationalAnalysis.strictGraphicalDeriv`. -/
lemma strictGraphicalDeriv_def (F : X → Set Y) (x : X) (y : Y) (u : X) :
    strictGraphicalDeriv F x y u =
      {v | (u, v) ∈ paratingentConeAt (SetValuedMap.graph F) (x, y)} := rfl

/-- Membership characterization for `VariationalAnalysis.strictGraphicalDeriv`. -/
@[simp, grind =]
lemma mem_strictGraphicalDeriv_iff {F : X → Set Y} {x u : X} {y v : Y} :
    v ∈ strictGraphicalDeriv F x y u ↔
      (u, v) ∈ paratingentConeAt (SetValuedMap.graph F) (x, y) := Iff.rfl

/-- Graph identity `SetValuedMap.graph (strictGraphicalDeriv F x y) = paratingentConeAt ...`. -/
theorem graph_strictGraphicalDeriv (F : X → Set Y) (x : X) (y : Y) :
    SetValuedMap.graph (strictGraphicalDeriv F x y) =
      paratingentConeAt (SetValuedMap.graph F) (x, y) := by ext ⟨u, v⟩; rfl

/-- Every value `strictGraphicalDeriv F x y u` is a closed subset of `Y`. -/
theorem isClosed_strictGraphicalDeriv (F : X → Set Y) (x : X) (y : Y) (u : X) :
    IsClosed (strictGraphicalDeriv F x y u) :=
  (isClosed_paratingentConeAt (SetValuedMap.graph F) (x, y)).preimage
    (continuous_const.prodMk continuous_id)

/-- Inclusion `graphicalDeriv F x y u ⊆ strictGraphicalDeriv F x y u`. -/
theorem graphicalDeriv_subset_strictGraphicalDeriv [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] (F : X → Set Y) (x : X) (y : Y) (u : X) :
    graphicalDeriv F x y u ⊆ strictGraphicalDeriv F x y u := fun _ hv ↦
  posTangentConeAt_subset_paratingentConeAt (SetValuedMap.graph F) (x, y) hv

/-- Antipodal symmetry of `strictGraphicalDeriv`. -/
theorem neg_mem_strictGraphicalDeriv [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] {F : X → Set Y} {x u : X} {y v : Y}
    (hv : v ∈ strictGraphicalDeriv F x y u) : -v ∈ strictGraphicalDeriv F x y (-u) := by
  rw [mem_strictGraphicalDeriv_iff, ← Prod.neg_mk]; exact neg_mem_paratingentConeAt hv

/-- Real homogeneity of `strictGraphicalDeriv`. -/
theorem smul_mem_strictGraphicalDeriv [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] {F : X → Set Y} {x u : X} {y v : Y}
    (hv : v ∈ strictGraphicalDeriv F x y u) (c : ℝ) :
    c • v ∈ strictGraphicalDeriv F x y (c • u) := by
  rw [mem_strictGraphicalDeriv_iff, ← Prod.smul_mk]; exact smul_mem_paratingentConeAt hv c

end StrictGraphicalDeriv

section StrictProtoDef

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Strict protodifferentiability of `F : X → Set Y` at `(x, y)`. -/
def IsStrictlyProtodifferentiableAt (F : X → Set Y) (x : X) (y : Y) : Prop :=
  (x, y) ∈ SetValuedMap.graph F ∧
    pkLimsup (fun p : (X × Y) × ℝ ↦ p.2⁻¹ • ((· - p.1) '' SetValuedMap.graph F))
      ((𝓝[SetValuedMap.graph F] (x, y)) ×ˢ (𝓝[>] (0 : ℝ))) =
    pkLiminf (fun p : (X × Y) × ℝ ↦ p.2⁻¹ • ((· - p.1) '' SetValuedMap.graph F))
      ((𝓝[SetValuedMap.graph F] (x, y)) ×ˢ (𝓝[>] (0 : ℝ)))

/-- Definitional unfolding of `VariationalAnalysis.IsStrictlyProtodifferentiableAt`. -/
lemma isStrictlyProtodifferentiableAt_def (F : X → Set Y) (x : X) (y : Y) :
    IsStrictlyProtodifferentiableAt F x y = ((x, y) ∈ SetValuedMap.graph F ∧
      pkLimsup (fun p : (X × Y) × ℝ ↦ p.2⁻¹ • ((· - p.1) '' SetValuedMap.graph F))
        ((𝓝[SetValuedMap.graph F] (x, y)) ×ˢ (𝓝[>] (0 : ℝ))) =
      pkLiminf (fun p : (X × Y) × ℝ ↦ p.2⁻¹ • ((· - p.1) '' SetValuedMap.graph F))
        ((𝓝[SetValuedMap.graph F] (x, y)) ×ˢ (𝓝[>] (0 : ℝ)))) := rfl

/-- Logical characterization of `VariationalAnalysis.IsStrictlyProtodifferentiableAt`. -/
@[simp, grind =]
lemma isStrictlyProtodifferentiableAt_iff {F : X → Set Y} {x : X} {y : Y} :
    IsStrictlyProtodifferentiableAt F x y ↔ (x, y) ∈ SetValuedMap.graph F ∧
      pkLimsup (fun p : (X × Y) × ℝ ↦ p.2⁻¹ • ((· - p.1) '' SetValuedMap.graph F))
        ((𝓝[SetValuedMap.graph F] (x, y)) ×ˢ (𝓝[>] (0 : ℝ))) =
      pkLiminf (fun p : (X × Y) × ℝ ↦ p.2⁻¹ • ((· - p.1) '' SetValuedMap.graph F))
        ((𝓝[SetValuedMap.graph F] (x, y)) ×ˢ (𝓝[>] (0 : ℝ))) := Iff.rfl

/-- Cone-equality characterization of `IsStrictlyProtodifferentiableAt`. -/
theorem isStrictlyProtodifferentiableAt_iff_paratingent_eq_clarkeRegular
    {F : X → Set Y} {x : X} {y : Y} :
    IsStrictlyProtodifferentiableAt F x y ↔
      (x, y) ∈ SetValuedMap.graph F ∧
        paratingentConeAt (SetValuedMap.graph F) (x, y) =
          clarkeRegularTangentConeAt (SetValuedMap.graph F) (x, y) := by
  rw [isStrictlyProtodifferentiableAt_iff,
    pkLimsup_diffQuot_eq_paratingentConeAt, pkLiminf_diffQuot_eq_clarkeRegularTangentConeAt]

private lemma mem_paratingentConeAt_graph_of_tendsto_secant
    {F : X → Set Y} {x : X} {y : Y}
    {xSeq x'Seq : ℕ → X} {ySeq y'Seq : ℕ → Y} {t : ℕ → ℝ} {u : X} {v : Y}
    (hxy : ∀ k, (xSeq k, ySeq k) ∈ SetValuedMap.graph F)
    (hx : Tendsto xSeq atTop (𝓝 x)) (hy : Tendsto ySeq atTop (𝓝 y))
    (hx'y' : ∀ k, (x'Seq k, y'Seq k) ∈ SetValuedMap.graph F)
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0))
    (hu : Tendsto (fun k ↦ (t k)⁻¹ • (x'Seq k - xSeq k)) atTop (𝓝 u))
    (hv : Tendsto (fun k ↦ (t k)⁻¹ • (y'Seq k - ySeq k)) atTop (𝓝 v)) :
    (u, v) ∈ paratingentConeAt (SetValuedMap.graph F) (x, y) := by
  rw [mem_paratingentConeAt_iff_exists_seq]
  refine ⟨fun k ↦ (xSeq k, ySeq k), t,
    fun k ↦ ((t k)⁻¹ • (x'Seq k - xSeq k), (t k)⁻¹ • (y'Seq k - ySeq k)),
    hxy, hx.prodMk_nhds hy, ht_pos, ht_lim, hu.prodMk_nhds hv, fun k ↦ ?_⟩
  change (_ + t k • _, _ + t k • _) ∈ SetValuedMap.graph F
  rw [add_smul_inv_smul_sub (ht_pos k).ne', add_smul_inv_smul_sub (ht_pos k).ne']; exact hx'y' k

/-- Sequential characterization of `IsStrictlyProtodifferentiableAt`. -/
theorem isStrictlyProtodifferentiableAt_iff_seq
    {F : X → Set Y} {x : X} {y : Y} :
    IsStrictlyProtodifferentiableAt F x y ↔
      (x, y) ∈ SetValuedMap.graph F ∧
        (∀ (xSeq x'Seq : ℕ → X) (ySeq y'Seq : ℕ → Y) (t : ℕ → ℝ) (u : X) (v : Y),
          (∀ k, (xSeq k, ySeq k) ∈ SetValuedMap.graph F) →
          Tendsto xSeq atTop (𝓝 x) → Tendsto ySeq atTop (𝓝 y) →
          (∀ k, (x'Seq k, y'Seq k) ∈ SetValuedMap.graph F) →
          (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
          Tendsto (fun k ↦ (t k)⁻¹ • (x'Seq k - xSeq k)) atTop (𝓝 u) →
          Tendsto (fun k ↦ (t k)⁻¹ • (y'Seq k - ySeq k)) atTop (𝓝 v) →
          (u, v) ∈ paratingentConeAt (SetValuedMap.graph F) (x, y)) ∧
        (∀ (u : X) (v : Y), (u, v) ∈ paratingentConeAt (SetValuedMap.graph F) (x, y) →
          ∀ (xSeq : ℕ → X) (ySeq : ℕ → Y) (t : ℕ → ℝ),
            (∀ k, (xSeq k, ySeq k) ∈ SetValuedMap.graph F) →
            Tendsto xSeq atTop (𝓝 x) → Tendsto ySeq atTop (𝓝 y) →
            (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
            ∃ (x'Seq : ℕ → X) (y'Seq : ℕ → Y),
              (∀ k, (x'Seq k, y'Seq k) ∈ SetValuedMap.graph F) ∧
              Tendsto (fun k ↦ (t k)⁻¹ • (x'Seq k - xSeq k)) atTop (𝓝 u) ∧
              Tendsto (fun k ↦ (t k)⁻¹ • (y'Seq k - ySeq k)) atTop (𝓝 v)) := by
  rw [isStrictlyProtodifferentiableAt_iff_paratingent_eq_clarkeRegular]
  refine ⟨fun ⟨hxy, heq⟩ ↦ ⟨hxy,
      fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 ↦
        mem_paratingentConeAt_graph_of_tendsto_secant h1 h2 h3 h4 h5 h6 h7 h8,
      fun u v huv xSeq ySeq t hxySeq hxSeq hySeq ht_pos ht_lim ↦ by
        rcases (mem_clarkeRegularTangentConeAt_iff_forall_seq.mp (heq ▸ huv))
          (fun k ↦ (xSeq k, ySeq k)) t hxySeq (hxSeq.prodMk_nhds hySeq) ht_pos ht_lim with
          ⟨w, hw_lim, hw_mem⟩
        exact ⟨fun k ↦ xSeq k + t k • (w k).1, fun k ↦ ySeq k + t k • (w k).2, hw_mem,
          ((continuous_fst.tendsto (u, v)).comp hw_lim).congr fun k ↦
            (inv_smul_add_smul_sub (ht_pos k).ne' (xSeq k) (w k).1).symm,
          ((continuous_snd.tendsto (u, v)).comp hw_lim).congr fun k ↦
            (inv_smul_add_smul_sub (ht_pos k).ne' (ySeq k) (w k).2).symm⟩⟩,
    fun ⟨hxy, _, hrec⟩ ↦ ⟨hxy, Subset.antisymm (fun ⟨u, v⟩ huv ↦ by
        rw [mem_clarkeRegularTangentConeAt_iff_forall_seq]
        intro pSeq t hpSeq hp_lim ht_pos ht_lim
        rcases hrec u v huv (fun k ↦ (pSeq k).1) (fun k ↦ (pSeq k).2) t hpSeq
            ((continuous_fst.tendsto (x, y)).comp hp_lim)
            ((continuous_snd.tendsto (x, y)).comp hp_lim) ht_pos ht_lim with
          ⟨x'Seq, y'Seq, hx'y', hu_lim, hv_lim⟩
        refine ⟨fun k ↦ ((t k)⁻¹ • (x'Seq k - (pSeq k).1), (t k)⁻¹ • (y'Seq k - (pSeq k).2)),
          hu_lim.prodMk_nhds hv_lim, fun k ↦ ?_⟩
        change (_ + t k • _, _ + t k • _) ∈ SetValuedMap.graph F
        rw [add_smul_inv_smul_sub (ht_pos k).ne', add_smul_inv_smul_sub (ht_pos k).ne']
        exact hx'y' k)
      (clarkeRegularTangentConeAt_subset_paratingentConeAt hxy)⟩⟩

private lemma exists_curve_of_forall_pos_eventually_graph
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x v : E} (hx : x ∈ S)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ S, ‖t⁻¹ • (y - x) - v‖ < ε) :
    ∃ ε > (0 : ℝ), ∃ ξ : ℝ → E, ξ 0 = x ∧ (∀ t ∈ Set.Ico (0 : ℝ) ε, ξ t ∈ S) ∧
      Tendsto (fun t ↦ t⁻¹ • (ξ t - x)) (𝓝[>] 0) (𝓝 v) := by
  classical
  have hex_r : ∀ k : ℕ, ∃ r > (0 : ℝ),
      ∀ t ∈ Set.Ioo (0 : ℝ) r, ∃ y ∈ S, ‖t⁻¹ • (y - x) - v‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    rcases (Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
      h (1 / ((k : ℝ) + 1)) (by positivity)) with ⟨r, hr, hrt⟩
    exact ⟨r, hr, fun t ht ↦ hrt (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1⟩
  choose r hr_pos hr using hex_r
  let δ : ℕ → ℝ := Nat.rec (min (r 0) 1) (fun k prev ↦ min (r (k + 1)) (prev / 2))
  have hδ_pos : ∀ k, 0 < δ k :=
    Nat.rec (lt_min (hr_pos 0) one_pos) fun _ ih ↦ lt_min (hr_pos _) (half_pos ih)
  have hδ_anti : Antitone δ :=
    antitone_nat_of_succ_le fun k ↦ (min_le_right _ _).trans (by linarith [hδ_pos k])
  have hδ_lim : Tendsto δ atTop (𝓝 (0 : ℝ)) := squeeze_zero (fun k ↦ (hδ_pos k).le)
    (Nat.rec (by simp [δ]) fun k ih ↦
      (min_le_right _ (δ k / 2)).trans (by rw [pow_succ]; linarith) : ∀ k, δ k ≤ (1 / 2 : ℝ) ^ k)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hex_ξ : ∀ t : ℝ, ∃ y : E, (t = 0 → y = x) ∧ (t ∈ Set.Ico (0 : ℝ) (δ 0) → y ∈ S) ∧
      ∀ K : ℕ, t ∈ Set.Ioo (0 : ℝ) (δ K) → ‖t⁻¹ • (y - x) - v‖ < 1 / ((K : ℝ) + 1) :=
    fun t ↦ by
    rcases em (t ∈ Set.Ioo (0 : ℝ) (δ 0)) with ht | ht
    · obtain ⟨M, hM⟩ := (hδ_lim.eventually (Iio_mem_nhds ht.1)).exists
      let s : Finset ℕ := (Finset.range (M + 1)).filter (fun m ↦ δ m ≤ t)
      have hM_mem : M ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self M), hM.le⟩
      obtain ⟨hm_range, hm_spec⟩ := Finset.mem_filter.mp (s.min'_mem ⟨M, hM_mem⟩)
      have hm_pos : 0 < s.min' ⟨M, hM_mem⟩ :=
        Nat.pos_of_ne_zero fun h0 ↦ not_lt_of_ge (h0 ▸ hm_spec) ht.2
      have hlt : t < δ (s.min' ⟨M, hM_mem⟩ - 1) := by
        by_contra hle; push Not at hle
        exact (Nat.sub_lt hm_pos Nat.one_pos).not_ge (Finset.min'_le s (s.min' ⟨M, hM_mem⟩ - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            ((Nat.sub_lt hm_pos Nat.one_pos).trans (Finset.mem_range.mp hm_range)), hle⟩))
      rcases hr (s.min' ⟨M, hM_mem⟩ - 1) t
          ⟨ht.1, hlt.trans_le (by cases s.min' ⟨M, hM_mem⟩ - 1 <;> exact min_le_left _ _)⟩ with
        ⟨y, hyS, hy_err⟩
      exact ⟨y, fun h0 ↦ absurd h0 ht.1.ne', fun _ ↦ hyS, fun K hK ↦
        hy_err.trans_le (one_div_le_one_div_of_le (by positivity) (by
          exact_mod_cast Nat.add_le_add_right (not_lt.mp fun hgt ↦ not_lt_of_ge
            (((Nat.sub_add_cancel hm_pos).symm ▸ hm_spec).trans'
              (hδ_anti (Nat.succ_le_of_lt hgt))) hK.2) 1))⟩
    · exact ⟨x, fun _ ↦ rfl, fun _ ↦ hx,
        fun K hK ↦ absurd ⟨hK.1, hK.2.trans_le (hδ_anti (Nat.zero_le K))⟩ ht⟩
  choose ξ hξ0 hξS hξ_err using hex_ξ
  refine ⟨δ 0, hδ_pos 0, ξ, hξ0 0 rfl, hξS, Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
  rcases exists_nat_one_div_lt hη with ⟨K, hK⟩
  filter_upwards [Ioo_mem_nhdsGT (hδ_pos K)] with t ht
  rw [dist_eq_norm]; exact (hξ_err t K ht).trans hK

/-- Every strictly protodifferentiable map at `(x, y)` is protodifferentiable at `(x, y)`. -/
theorem IsStrictlyProtodifferentiableAt.isProtodifferentiableAt
    {F : X → Set Y} {x : X} {y : Y} (hF : IsStrictlyProtodifferentiableAt F x y) :
    IsProtodifferentiableAt F x y := by
  rw [isStrictlyProtodifferentiableAt_iff_paratingent_eq_clarkeRegular] at hF
  refine ⟨hF.1, fun ⟨u, v⟩ huv ↦ exists_curve_of_forall_pos_eventually_graph hF.1 fun ε hε ↦ ?_⟩
  have hcl : (u, v) ∈ clarkeRegularTangentConeAt (SetValuedMap.graph F) (x, y) :=
    hF.2 ▸ posTangentConeAt_subset_paratingentConeAt (SetValuedMap.graph F) (x, y) huv
  rcases (mem_clarkeRegularTangentConeAt_iff_ball.mp hcl) ε hε with ⟨δ, hδ, hstep⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rcases hstep (x, y) ⟨hF.1, Metric.mem_ball_self hδ⟩ t ht with ⟨w, hw, hmem⟩
  refine ⟨(x, y) + t • w, hmem, ?_⟩
  rw [inv_smul_add_smul_sub ht.1.ne']; simpa [dist_eq_norm] using hw

end StrictProtoDef

end StrictProtoDiff

/-! ### Tangent Cone Subspace and Coincidence Chain under Strict Proto-Differentiability -/

section TangentConeChain

section GeneralNormed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Graph identity between `posTangentConeAt` and `strictGraphicalDeriv` under strict
protodifferentiability. -/
theorem posTangentConeAt_eq_strictGraphicalDeriv_of_isStrictlyProtodifferentiableAt
    {F : X → Set Y} {x : X} {y : Y} (hF : IsStrictlyProtodifferentiableAt F x y) :
    posTangentConeAt (SetValuedMap.graph F) (x, y) =
      SetValuedMap.graph (strictGraphicalDeriv F x y) := by
  rw [isStrictlyProtodifferentiableAt_iff_paratingent_eq_clarkeRegular] at hF
  rw [graph_strictGraphicalDeriv, hF.2]
  exact Subset.antisymm (hF.2 ▸ posTangentConeAt_subset_paratingentConeAt _ _)
    (clarkeRegularTangentConeAt_subset_posTangentConeAt hF.1)

/-- Coincidence of `graphicalDeriv F x y` and `strictGraphicalDeriv F x y`. -/
theorem graphicalDeriv_eq_strictGraphicalDeriv_of_isStrictlyProtodifferentiableAt
    {F : X → Set Y} {x : X} {y : Y} (hF : IsStrictlyProtodifferentiableAt F x y) :
    graphicalDeriv F x y = strictGraphicalDeriv F x y := by
  ext u v; change (u, v) ∈ SetValuedMap.graph (graphicalDeriv F x y) ↔
    (u, v) ∈ SetValuedMap.graph (strictGraphicalDeriv F x y)
  rw [graph_graphicalDeriv,
    posTangentConeAt_eq_strictGraphicalDeriv_of_isStrictlyProtodifferentiableAt hF]

/-- Coincidence of `clarkeRegularTangentConeAt` and `posTangentConeAt` of `SetValuedMap.graph F`. -/
theorem clarkeRegularTangentConeAt_eq_posTangentConeAt_of_isStrictlyProtodifferentiableAt
    {F : X → Set Y} {x : X} {y : Y} (hF : IsStrictlyProtodifferentiableAt F x y) :
    clarkeRegularTangentConeAt (SetValuedMap.graph F) (x, y) =
      posTangentConeAt (SetValuedMap.graph F) (x, y) := by
  have h1 := posTangentConeAt_eq_strictGraphicalDeriv_of_isStrictlyProtodifferentiableAt hF
  rw [graph_strictGraphicalDeriv] at h1
  exact (isStrictlyProtodifferentiableAt_iff_paratingent_eq_clarkeRegular.mp hF).2.symm.trans
    h1.symm

/-- Submodule structure on `posTangentConeAt (SetValuedMap.graph F) (x, y)`. -/
def posTangentConeSubmodule {F : X → Set Y} {x : X} {y : Y}
    (hF : IsStrictlyProtodifferentiableAt F x y) : Submodule ℝ (X × Y) where
  carrier := posTangentConeAt (SetValuedMap.graph F) (x, y)
  zero_mem' := zero_mem_posTangentConeAt_of_mem hF.1
  add_mem' {p q} hp hq := by
    rw [← clarkeRegularTangentConeAt_eq_posTangentConeAt_of_isStrictlyProtodifferentiableAt hF]
      at hp hq ⊢
    exact add_mem_clarkeRegularTangentConeAt hp hq
  smul_mem' c p hp := by
    rcases le_total 0 c with hc | hc
    · exact smul_mem_posTangentConeAt hp hc
    · have h3 := posTangentConeAt_eq_strictGraphicalDeriv_of_isStrictlyProtodifferentiableAt hF
      rw [graph_strictGraphicalDeriv] at h3
      exact h3 ▸ smul_mem_paratingentConeAt (posTangentConeAt_subset_paratingentConeAt _ _ hp) c

/-- Coercion of `posTangentConeSubmodule hF` to `Set (X × Y)`. -/
@[simp, grind =]
lemma coe_posTangentConeSubmodule {F : X → Set Y} {x : X} {y : Y}
    (hF : IsStrictlyProtodifferentiableAt F x y) :
    (posTangentConeSubmodule hF : Set (X × Y)) =
      posTangentConeAt (SetValuedMap.graph F) (x, y) := rfl

/-- Membership characterization for `posTangentConeSubmodule hF`. -/
@[simp, grind =]
lemma mem_posTangentConeSubmodule_iff {F : X → Set Y} {x : X} {y : Y}
    (hF : IsStrictlyProtodifferentiableAt F x y) {p : X × Y} :
    p ∈ posTangentConeSubmodule hF ↔ p ∈ posTangentConeAt (SetValuedMap.graph F) (x, y) := Iff.rfl

/-- Under strict protodifferentiability, `posTangentConeAt (SetValuedMap.graph F) (x, y)` is a
linear subspace. -/
theorem isSubmodule_posTangentConeAt_of_isStrictlyProtodifferentiableAt
    {F : X → Set Y} {x : X} {y : Y} (hF : IsStrictlyProtodifferentiableAt F x y) :
    ∃ M : Submodule ℝ (X × Y),
      (M : Set (X × Y)) = posTangentConeAt (SetValuedMap.graph F) (x, y) :=
  ⟨posTangentConeSubmodule hF, rfl⟩

/-- Upper semicontinuity: `pkLimsup (posTangentConeAt S) (𝓝[S] p) ⊆ paratingentConeAt S p`. -/
theorem pkLimsup_posTangentConeAt_subset_paratingentConeAt
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (S : Set E) (p : E) :
    pkLimsup (posTangentConeAt S) (𝓝[S] p) ⊆ paratingentConeAt S p := by
  intro v hv; rw [mem_pkLimsup_iff] at hv; rw [mem_paratingentConeAt_iff]
  intro U hU V hV δ hδ
  rcases ((hv (interior V) (interior_mem_nhds.mpr hV)).and_eventually
      (inter_mem_nhdsWithin S (interior_mem_nhds.mpr hU))).exists with
    ⟨q, ⟨w₁, hw₁V, hw₁T⟩, hqS, hqU⟩
  rcases (mem_paratingentConeAt_iff.mp (posTangentConeAt_subset_paratingentConeAt S q hw₁T))
      (interior U) (isOpen_interior.mem_nhds hqU)
      (interior V) (isOpen_interior.mem_nhds hw₁V) δ hδ with
    ⟨y, ⟨hyS, hyU⟩, t, ht, w, hwV, hy'S⟩
  exact ⟨y, ⟨hyS, interior_subset hyU⟩, t, ht, w, interior_subset hwV, hy'S⟩

end GeneralNormed
section ProperChain

private lemma norm_add_ball_le {E : Type*} [SeminormedAddCommGroup E] {w u : E} {η : ℝ}
    (hu : u ∈ Metric.ball w η) : ‖u‖ ≤ ‖w‖ + η := by
  have h1 : ‖u - w‖ < η := by simpa [dist_eq_norm] using hu
  calc ‖u‖ = ‖w + (u - w)‖ := by congr 1; abel
    _ ≤ ‖w‖ + ‖u - w‖ := norm_add_le _ _
    _ ≤ ‖w‖ + η := add_le_add le_rfl h1.le

private lemma clarkeRegular_key_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {S : Set E} {p w : E} {r δ₁ ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε)
    (hclosed : IsClosed (S ∩ Metric.closedBall p r))
    (hstep : ∀ y ∈ S ∩ Metric.closedBall p r, ∀ t ∈ Set.Ioo (0 : ℝ) δ₁,
      ∃ z ∈ Metric.ball w (ε / 2), y + t • z ∈ S)
    {q : E} (hqS : q ∈ S) (hq_ball : q ∈ Metric.ball p (r / 2))
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt_r : τ * (‖w‖ + ε / 2) ≤ r / 4) (hτ_lt_δ₁ : τ < δ₁) :
    ∃ z ∈ Metric.closedBall w (ε / 2), q + τ • z ∈ S := by
  classical
  let t : ℕ → ℝ := fun k ↦ τ / (2 : ℝ) ^ (k + 1)
  let s : ℕ → ℝ := Nat.rec 0 (fun k prev ↦ prev + t k)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
  have hs_id : ∀ k, s k + τ / (2 : ℝ) ^ k = τ := Nat.rec (by simp [s]) fun k ih ↦ by
    have hhalf : τ / (2 : ℝ) ^ (k + 1) + τ / (2 : ℝ) ^ (k + 1) = τ / (2 : ℝ) ^ k :=
      by rw [pow_succ]; ring
    change s k + t k + τ / (2 : ℝ) ^ (k + 1) = τ; dsimp only [t]; linarith
  have hcb_bound : ∀ k yk, ‖yk - q‖ ≤ s k * (‖w‖ + ε / 2) → yk ∈ Metric.closedBall p r := by
    intro k yk hyk_dist; rw [Metric.mem_closedBall, dist_eq_norm]
    have hqp : ‖q - p‖ < r / 2 := by simpa [dist_eq_norm] using hq_ball
    have hs_lt : s k < τ := by linarith [hs_id k, show 0 < τ / (2 : ℝ) ^ k by positivity]
    have hsk_le : s k * (‖w‖ + ε / 2) ≤ r / 4 :=
      (mul_le_mul_of_nonneg_right hs_lt.le (by positivity)).trans hτ_lt_r
    have htri := norm_add_le (yk - q) (q - p)
    rw [show (yk - q) + (q - p) = yk - p by abel] at htri; linarith
  let State : ℕ → Type _ := fun k ↦ {y : E // y ∈ S ∧ ‖y - q‖ ≤ s k * (‖w‖ + ε / 2)}
  have hnext : ∀ k (st : State k), ∃ u ∈ Metric.ball w (ε / 2),
      st.1 + t k • u ∈ S ∧ ‖(st.1 + t k • u) - q‖ ≤ s (k + 1) * (‖w‖ + ε / 2) := by
    intro k ⟨yk, hykS, hyk_dist⟩
    rcases hstep yk ⟨hykS, hcb_bound k yk hyk_dist⟩ (t k)
        ⟨ht_pos k, (div_lt_self hτ_pos (one_lt_pow₀ one_lt_two
          (Nat.succ_ne_zero k))).trans hτ_lt_δ₁⟩ with ⟨uk, huk_ball, hukS⟩
    refine ⟨uk, huk_ball, hukS, ?_⟩; change _ ≤ (s k + t k) * (‖w‖ + ε / 2); rw [add_mul]
    have htri := norm_add_le (yk - q) (t k • uk)
    rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le,
      show (yk - q) + t k • uk = (yk + t k • uk) - q by abel] at htri
    nlinarith [norm_add_ball_le huk_ball, ht_pos k]
  let seq : ∀ k, State k := Nat.rec ⟨q, hqS, by simp [s]⟩ fun k prev ↦
    ⟨prev.1 + t k • Classical.choose (hnext k prev),
      (Classical.choose_spec (hnext k prev)).2.1, (Classical.choose_spec (hnext k prev)).2.2⟩
  let y : ℕ → E := fun k ↦ (seq k).1
  let u : ℕ → E := fun k ↦ Classical.choose (hnext k (seq k))
  have hu_ball : ∀ k, u k ∈ Metric.ball w (ε / 2) := fun k ↦
    (Classical.choose_spec (hnext k (seq k))).1
  have hy_cauchy : CauchySeq y := by
    refine cauchySeq_of_le_geometric_two (C := τ * (‖w‖ + ε / 2)) fun k ↦ ?_
    rw [dist_eq_norm, norm_sub_rev, show y (k + 1) = y k + t k • u k from rfl,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
    exact (mul_le_mul_of_nonneg_left (norm_add_ball_le (hu_ball k)) (ht_pos k).le).trans_eq
      (by dsimp only [t]; rw [pow_succ]; ring)
  rcases cauchySeq_tendsto_of_isComplete hclosed.isComplete
      (fun k ↦ ⟨(seq k).2.1, hcb_bound k (y k) (seq k).2.2⟩) hy_cauchy with
    ⟨yInf, ⟨hyInfS, _⟩, hy_lim⟩
  have herr_ind : ∀ k, ‖(y k - q) - s k • w‖ ≤ s k * (ε / 2) := Nat.rec (by simp [y, seq, s])
    fun k ih ↦ by
      have h1 : ‖u k - w‖ < ε / 2 := by simpa [dist_eq_norm] using hu_ball k
      have htri := norm_add_le ((y k - q) - s k • w) (t k • (u k - w))
      rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le] at htri
      change ‖(y k + t k • u k - q) - (s k + t k) • w‖ ≤ (s k + t k) * (ε / 2)
      rw [add_smul, add_mul, show (y k + t k • u k - q) - (s k • w + t k • w) =
          ((y k - q) - s k • w) + t k • (u k - w) by rw [smul_sub]; abel]
      nlinarith [ht_pos k]
  have hs_lim : Tendsto s atTop (𝓝 τ) := by
    have hpow : Tendsto (fun k : ℕ ↦ τ * (1 / 2 : ℝ) ^ k) atTop (𝓝 (τ * 0)) :=
      (tendsto_const_nhds (x := τ)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    refine (by simpa using (tendsto_const_nhds (x := τ)).sub hpow :
        Tendsto (fun k : ℕ ↦ τ - τ * (1 / 2 : ℝ) ^ k) atTop (𝓝 τ)).congr fun k ↦ ?_
    have hk := hs_id k
    have hdiv : τ / (2 : ℝ) ^ k = τ * (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow, div_eq_mul_inv]
    linarith
  have hlim_err : ‖(yInf - q) - τ • w‖ ≤ τ * (ε / 2) := le_of_tendsto_of_tendsto
    ((hy_lim.sub tendsto_const_nhds).sub (hs_lim.smul tendsto_const_nhds)).norm
    (hs_lim.mul_const (ε / 2)) (Eventually.of_forall herr_ind)
  have hdiff_id : τ⁻¹ • (yInf - q) - w = τ⁻¹ • ((yInf - q) - τ • w) := by
    calc τ⁻¹ • (yInf - q) - w
        = τ⁻¹ • (yInf - q) - τ⁻¹ • (τ • w) := by
          rw [smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
      _ = τ⁻¹ • ((yInf - q) - τ • w) := (smul_sub _ _ _).symm
  refine ⟨τ⁻¹ • (yInf - q), ?_, (add_smul_inv_smul_sub hτ_pos.ne' q yInf).symm ▸ hyInfS⟩
  rw [Metric.mem_closedBall, dist_eq_norm, hdiff_id, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le)]
  exact (mul_le_mul_of_nonneg_left hlim_err (inv_nonneg.mpr hτ_pos.le)).trans_eq
    (by field_simp [hτ_pos.ne'])

/-- In a proper normed space, if `S` is locally closed at `p`, then
`clarkeRegularTangentConeAt S p ⊆ pkLiminf (posTangentConeAt S) (𝓝[S] p)`. -/
theorem clarkeRegularTangentConeAt_subset_pkLiminf_posTangentConeAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} {p : E} (hclosed : ∃ W ∈ 𝓝 p, IsClosed (S ∩ W)) :
    clarkeRegularTangentConeAt S p ⊆ pkLiminf (posTangentConeAt S) (𝓝[S] p) := by
  intro w hw; rw [mem_pkLiminf_iff]; intro V hV
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε₁, hε₁, hV_ball⟩
  set ε : ℝ := ε₁ / 2; have hε : 0 < ε := half_pos hε₁
  rcases (mem_clarkeRegularTangentConeAt_iff_exists.mp hw) (Metric.ball w (ε / 2))
    (Metric.ball_mem_nhds w (half_pos hε)) with ⟨U₁, hU₁, δ₁, hδ₁, hstep₁⟩
  rcases hclosed with ⟨W, hW, hSW_closed⟩
  rcases Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem hU₁ hW) with ⟨r, hr, hr_sub⟩
  have hS_cb_closed : IsClosed (S ∩ Metric.closedBall p r) := by
    rw [show S ∩ Metric.closedBall p r = (S ∩ W) ∩ Metric.closedBall p r by
      ext z; simp only [mem_inter_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (hr_sub h2).2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
    exact hSW_closed.inter Metric.isClosed_closedBall
  set δ : ℝ := min (δ₁ / 2) (r / (4 * (‖w‖ + ε / 2 + 1)))
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds p (half_pos hr)] with q hq_ball hqS
  let τ : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hτ_pos : ∀ n, 0 < τ n := fun n ↦ by positivity
  have hτ_lim : Tendsto τ atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1) using 2; simp [add_assoc]; norm_num
    simpa [τ, div_eq_mul_inv] using (tendsto_const_nhds (x := δ)).mul h1
  choose z hz_cb hzS using fun n ↦ by
    have hτ_le_δ : τ n ≤ δ := div_le_self hδ.le (by linarith)
    have hτ_lt_r : τ n * (‖w‖ + ε / 2) ≤ r / 4 := by
      have hpos : 0 < ‖w‖ + ε / 2 + 1 := by positivity
      have hle : ‖w‖ + ε / 2 ≤ ‖w‖ + ε / 2 + 1 := by linarith
      exact (mul_le_mul_of_nonneg_right (hτ_le_δ.trans (min_le_right _ _)) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [hpos.ne']))
    exact clarkeRegular_key_step hr hε hS_cb_closed
      (fun y ⟨hyS, hy_cb⟩ t ht ↦ hstep₁ y ⟨hyS, (hr_sub hy_cb).1⟩ t ht) hqS hq_ball (hτ_pos n)
      hτ_lt_r (hτ_le_δ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
  rcases (isCompact_closedBall w (ε / 2)).isSeqCompact hz_cb with ⟨w', hw'_cb, φ, hφ, hw'_lim⟩
  exact ⟨w', ((Metric.closedBall_subset_ball (half_lt_self hε₁)).trans hV_ball)
      (Metric.closedBall_subset_closedBall (half_le_self hε.le) hw'_cb),
    mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨τ ∘ φ, z ∘ φ, fun n ↦ hτ_pos (φ n),
      hτ_lim.comp hφ.tendsto_atTop, hw'_lim, fun n ↦ hzS (φ n)⟩⟩

end ProperChain

section MainChain

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]

/-- Painlevé–Kuratowski lower limit of `posTangentConeAt (SetValuedMap.graph F)` along
`𝓝[SetValuedMap.graph F] (x, y)` under strict protodifferentiability and local closedness. -/
theorem pkLiminf_posTangentConeAt_eq_of_isStrictlyProtodifferentiableAt
    {F : X → Set Y} {x : X} {y : Y} (hF : IsStrictlyProtodifferentiableAt F x y)
    (hclosed : ∃ W ∈ 𝓝 (x, y), IsClosed (SetValuedMap.graph F ∩ W)) :
    pkLiminf (posTangentConeAt (SetValuedMap.graph F)) (𝓝[SetValuedMap.graph F] (x, y)) =
      posTangentConeAt (SetValuedMap.graph F) (x, y) := by
  have : (𝓝[SetValuedMap.graph F] (x, y)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hF.1)
  have h1 := posTangentConeAt_eq_strictGraphicalDeriv_of_isStrictlyProtodifferentiableAt hF
  rw [graph_strictGraphicalDeriv] at h1
  exact Subset.antisymm ((pkLiminf_subset_pkLimsup _ _).trans
      ((pkLimsup_posTangentConeAt_subset_paratingentConeAt _ _).trans h1.symm.subset))
    (by rw [← clarkeRegularTangentConeAt_eq_posTangentConeAt_of_isStrictlyProtodifferentiableAt hF]
        exact clarkeRegularTangentConeAt_subset_pkLiminf_posTangentConeAt hclosed)

/-- Painlevé–Kuratowski upper limit of `posTangentConeAt (SetValuedMap.graph F)` along
`𝓝[SetValuedMap.graph F] (x, y)` under strict protodifferentiability and local closedness. -/
theorem pkLimsup_posTangentConeAt_eq_of_isStrictlyProtodifferentiableAt
    {F : X → Set Y} {x : X} {y : Y} (hF : IsStrictlyProtodifferentiableAt F x y)
    (hclosed : ∃ W ∈ 𝓝 (x, y), IsClosed (SetValuedMap.graph F ∩ W)) :
    pkLimsup (posTangentConeAt (SetValuedMap.graph F)) (𝓝[SetValuedMap.graph F] (x, y)) =
      posTangentConeAt (SetValuedMap.graph F) (x, y) := by
  have : (𝓝[SetValuedMap.graph F] (x, y)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hF.1)
  have h1 := posTangentConeAt_eq_strictGraphicalDeriv_of_isStrictlyProtodifferentiableAt hF
  rw [graph_strictGraphicalDeriv] at h1
  exact Subset.antisymm
    ((pkLimsup_posTangentConeAt_subset_paratingentConeAt _ _).trans h1.symm.subset)
    (by rw [← pkLiminf_posTangentConeAt_eq_of_isStrictlyProtodifferentiableAt hF hclosed]
        exact pkLiminf_subset_pkLimsup _ _)

/-- Full tangent cone coincidence chain under strict protodifferentiability at `(x, y)` when
`SetValuedMap.graph F` is locally closed at `(x, y)`. -/
theorem tangentCone_chain_of_isStrictlyProtodifferentiableAt
    {F : X → Set Y} {x : X} {y : Y} (hF : IsStrictlyProtodifferentiableAt F x y)
    (hclosed : ∃ W ∈ 𝓝 (x, y), IsClosed (SetValuedMap.graph F ∩ W)) :
    SetValuedMap.graph (graphicalDeriv F x y) = posTangentConeAt (SetValuedMap.graph F) (x, y) ∧
      posTangentConeAt (SetValuedMap.graph F) (x, y) =
        clarkeRegularTangentConeAt (SetValuedMap.graph F) (x, y) ∧
      clarkeRegularTangentConeAt (SetValuedMap.graph F) (x, y) =
        SetValuedMap.graph (strictGraphicalDeriv F x y) ∧
      pkLimsup (posTangentConeAt (SetValuedMap.graph F)) (𝓝[SetValuedMap.graph F] (x, y)) =
        posTangentConeAt (SetValuedMap.graph F) (x, y) ∧
      pkLiminf (posTangentConeAt (SetValuedMap.graph F)) (𝓝[SetValuedMap.graph F] (x, y)) =
        posTangentConeAt (SetValuedMap.graph F) (x, y) ∧
      (∀ (xSeq : ℕ → X) (ySeq : ℕ → Y) (uSeq : ℕ → X) (vSeq : ℕ → Y) (u : X) (v : Y),
        (∀ k, (xSeq k, ySeq k) ∈ SetValuedMap.graph F) →
        Tendsto xSeq atTop (𝓝 x) → Tendsto ySeq atTop (𝓝 y) →
        (∀ k, (uSeq k, vSeq k) ∈ posTangentConeAt (SetValuedMap.graph F) (xSeq k, ySeq k)) →
        Tendsto uSeq atTop (𝓝 u) → Tendsto vSeq atTop (𝓝 v) →
        (u, v) ∈ posTangentConeAt (SetValuedMap.graph F) (x, y)) ∧
      (∀ (u : X) (v : Y), (u, v) ∈ posTangentConeAt (SetValuedMap.graph F) (x, y) →
        ∀ (xSeq : ℕ → X) (ySeq : ℕ → Y),
          (∀ k, (xSeq k, ySeq k) ∈ SetValuedMap.graph F) →
          Tendsto xSeq atTop (𝓝 x) → Tendsto ySeq atTop (𝓝 y) →
          ∃ (uSeq : ℕ → X) (vSeq : ℕ → Y),
            (∀ k, (uSeq k, vSeq k) ∈ posTangentConeAt (SetValuedMap.graph F) (xSeq k, ySeq k)) ∧
            Tendsto uSeq atTop (𝓝 u) ∧ Tendsto vSeq atTop (𝓝 v)) := by
  have hpos_strict := posTangentConeAt_eq_strictGraphicalDeriv_of_isStrictlyProtodifferentiableAt hF
  have hcl_pos :=
    clarkeRegularTangentConeAt_eq_posTangentConeAt_of_isStrictlyProtodifferentiableAt hF
  have hlimsup := pkLimsup_posTangentConeAt_eq_of_isStrictlyProtodifferentiableAt hF hclosed
  have hliminf := pkLiminf_posTangentConeAt_eq_of_isStrictlyProtodifferentiableAt hF hclosed
  refine ⟨graph_graphicalDeriv F x y, hcl_pos.symm, hcl_pos.trans hpos_strict, hlimsup, hliminf,
    fun xSeq ySeq uSeq vSeq u v hxySeq hxSeq hySeq huvSeq huSeq hvSeq ↦
      (hlimsup ▸ mem_pkLimsup_nhdsWithin_iff_exists_seq).mpr
        ⟨fun k ↦ (xSeq k, ySeq k), fun k ↦ (uSeq k, vSeq k),
          hxySeq, hxSeq.prodMk_nhds hySeq, huvSeq, huSeq.prodMk_nhds hvSeq⟩,
    fun u v huv xSeq ySeq hxySeq hxSeq hySeq ↦ by
      rw [← hliminf, mem_pkLiminf_nhdsWithin_iff_forall_seq
        (fun q hq ↦ ⟨0, zero_mem_posTangentConeAt_of_mem hq⟩)] at huv
      rcases huv (fun k ↦ (xSeq k, ySeq k)) hxySeq (hxSeq.prodMk_nhds hySeq) with
        ⟨wSeq, hwSeq_mem, hwSeq_lim⟩
      exact ⟨fun k ↦ (wSeq k).1, fun k ↦ (wSeq k).2, hwSeq_mem,
        (continuous_fst.tendsto (u, v)).comp hwSeq_lim,
        (continuous_snd.tendsto (u, v)).comp hwSeq_lim⟩⟩

end MainChain
end TangentConeChain

/-! ### Single-Valued Locally Lipschitz Equivalence and Witnesses -/

section SingleValued
section GeneralSingleValued

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Strict Fréchet differentiability of `F` at `x` implies strict protodifferentiability of
`z ↦ {F z}` at `(x, F x)`. -/
theorem isStrictlyProtodifferentiableAt_singleton_of_hasStrictFDerivAt
    {F : E → F'} {L : E →L[ℝ] F'} {x : E} (hF : HasStrictFDerivAt F L x) :
    IsStrictlyProtodifferentiableAt (fun z ↦ {F z}) x (F x) := by
  rw [isStrictlyProtodifferentiableAt_iff_seq]
  refine ⟨rfl, fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 ↦
      mem_paratingentConeAt_graph_of_tendsto_secant h1 h2 h3 h4 h5 h6 h7 h8, ?_⟩
  intro u v huv xSeq ySeq t hxySeq hxSeq _ ht_pos ht_lim
  have hv_eq : v = L u := by
    rw [mem_paratingentConeAt_iff_exists_seq] at huv
    rcases huv with ⟨pSeq, sSeq, wSeq, hpSeq, hp_lim, hs_pos, hs_lim, hw_lim, hp'Seq⟩
    have hp1_lim := (continuous_fst.tendsto (x, F x)).comp hp_lim
    have hw1_lim := (continuous_fst.tendsto (u, v)).comp hw_lim
    have hdiff_lim : Tendsto (fun k ↦ (wSeq k).2 - L (wSeq k).1) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let δ : ℝ := ε / (‖u‖ + 2); have hδ : 0 < δ := by positivity
      rcases eventually_atTop.mp ((((tendsto_add_smul_nhds hp1_lim hs_lim hw1_lim).prodMk_nhds
          hp1_lim).eventually (hF.isLittleO.bound hδ)).and
          (hw1_lim.eventually (Metric.ball_mem_nhds u one_pos))) with ⟨N, hN⟩
      refine ⟨N, fun k hk ↦ ?_⟩; rcases hN k hk with ⟨hbound, hu_ball⟩
      rw [dist_zero_right, show (wSeq k).2 - L (wSeq k).1 =
          (sSeq k)⁻¹ • (F ((pSeq k).1 + sSeq k • (wSeq k).1) - F (pSeq k).1) - L (wSeq k).1 by
        rw [show F ((pSeq k).1 + sSeq k • (wSeq k).1) - F (pSeq k).1 = sSeq k • (wSeq k).2 by
          have h1 : (pSeq k).2 = F (pSeq k).1 := hpSeq k
          have h2 : (pSeq k).2 + sSeq k • (wSeq k).2 = F ((pSeq k).1 + sSeq k • (wSeq k).1) :=
            hp'Seq k
          rw [← h2, ← h1]; abel, smul_smul, inv_mul_cancel₀ (hs_pos k).ne', one_smul]]
      exact (norm_inv_smul_sub_le L (hs_pos k) hbound).trans_lt
        ((mul_lt_mul_of_pos_left ((norm_add_ball_le hu_ball).trans_lt (by linarith)) hδ).trans_eq
          (div_mul_cancel₀ ε (by positivity)))
    exact sub_eq_zero.mp (tendsto_nhds_unique
      (((continuous_snd.tendsto (u, v)).comp hw_lim).sub ((L.continuous.tendsto u).comp hw1_lim))
      hdiff_lim)
  subst hv_eq
  refine ⟨fun k ↦ xSeq k + t k • u, fun k ↦ F (xSeq k + t k • u), fun _ ↦ rfl,
    tendsto_const_nhds.congr fun k ↦ (inv_smul_add_smul_sub (ht_pos k).ne' (xSeq k) u).symm, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / (‖u‖ + 1); have hδ : 0 < δ := by positivity
  rcases eventually_atTop.mp (((tendsto_add_smul_nhds hxSeq ht_lim
      tendsto_const_nhds).prodMk_nhds hxSeq).eventually (hF.isLittleO.bound hδ)) with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_eq_norm, show ySeq k = F (xSeq k) from hxySeq k]
  exact (norm_inv_smul_sub_le L (ht_pos k) (hN k hk)).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one ‖u‖) hδ).trans_eq (div_mul_cancel₀ ε (by positivity)))

end GeneralSingleValued

section FiniteDimSingleValued

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F'] in
private lemma exists_small_pos_secant_approx {F : E → F'} {z d : E}
    (hz : DifferentiableAt ℝ F z) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ ‖t⁻¹ • (F (z + t • d) - F z) - fderiv ℝ F z d‖ < ε := by
  let η : ℝ := ε / (‖d‖ + 1); have hη : 0 < η := by positivity
  rcases Metric.eventually_nhds_iff.mp
      ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hz.hasFDerivAt).bound hη) with ⟨r, hr, hr_sub⟩
  set t : ℝ := min (r / (2 * (‖d‖ + 1))) (ε / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (half_pos hε)
  refine ⟨t, ht_pos, (min_le_right _ _).trans_lt (half_lt_self hε),
    (norm_inv_smul_sub_le (fderiv ℝ F z) ht_pos ?_).trans_lt
      ((mul_lt_mul_of_pos_left (lt_add_one ‖d‖) hη).trans_eq (div_mul_cancel₀ ε (by positivity)))⟩
  rw [add_sub_cancel_left]; refine hr_sub ?_
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hpos : 0 < ‖d‖ + 1 := by positivity
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans_lt
    (((mul_lt_mul_of_pos_left (lt_add_one ‖d‖) (by positivity)).trans_eq
      (by field_simp [hpos.ne'])).trans (half_lt_self hr))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F'] in
private lemma vertical_paratingent_eq_zero_of_lipschitzOnWith {F : E → F'} {K : ℝ≥0} {U : Set E}
    {x : E} (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) {v : F'}
    (hv : ((0 : E), v) ∈ paratingentConeAt (SetValuedMap.graph (fun z ↦ {F z})) (x, F x)) :
    v = 0 := by
  rw [mem_paratingentConeAt_iff_exists_seq] at hv
  rcases hv with ⟨pSeq, t, wSeq, hpSeq, hp_lim, ht_pos, ht_lim, hw_lim, hp'Seq⟩
  have hp1_lim : Tendsto (fun k ↦ (pSeq k).1) atTop (𝓝 x) :=
    (continuous_fst.tendsto (x, F x)).comp hp_lim
  have hw1_lim : Tendsto (fun k ↦ (wSeq k).1) atTop (𝓝 (0 : E)) :=
    (continuous_fst.tendsto ((0 : E), v)).comp hw_lim
  have hev_le : ∀ᶠ k in atTop, ‖(wSeq k).2‖ ≤ (K : ℝ) * ‖(wSeq k).1‖ := by
    filter_upwards [hp1_lim.eventually hU,
      (tendsto_add_smul_nhds hp1_lim ht_lim hw1_lim).eventually hU] with k hk1 hk2
    rw [show (wSeq k).2 = (t k)⁻¹ • (F ((pSeq k).1 + t k • (wSeq k).1) - F (pSeq k).1) by
        have h1 : (pSeq k).2 = F (pSeq k).1 := hpSeq k
        have h2 : (pSeq k).2 + t k • (wSeq k).2 = F ((pSeq k).1 + t k • (wSeq k).1) := hp'Seq k
        rw [show F ((pSeq k).1 + t k • (wSeq k).1) - F (pSeq k).1 = t k • (wSeq k).2 by
          rw [← h2, ← h1]; abel, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
    have hdist := hF.dist_le_mul _ hk2 _ hk1
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (ht_pos k).le] at hdist
    exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (ht_pos k).le)).trans_eq
      (by field_simp [(ht_pos k).ne'])
  have hv_norm : ‖v‖ ≤ (K : ℝ) * ‖(0 : E)‖ := le_of_tendsto_of_tendsto
    ((continuous_snd.tendsto ((0 : E), v)).comp hw_lim).norm
    (tendsto_const_nhds.mul hw1_lim.norm) hev_le
  rw [norm_zero, mul_zero] at hv_norm; exact norm_le_zero_iff.mp hv_norm

private lemma exists_ball_clarkeJacobian_sub_le {F : E → F'} {K : ℝ≥0} {U : Set E} {x : E}
    {L : E →L[ℝ] F'} (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hCJ : clarkeJacobian F x = {L}) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), Metric.ball x r ⊆ interior U ∧
      ∀ q ∈ Metric.ball x r, ∀ M ∈ clarkeJacobian F q, ‖M - L‖ ≤ ε := by
  rcases Metric.mem_nhds_iff.mp (interior_mem_nhds.mpr hU) with ⟨r₀, hr₀, hr₀_sub⟩
  by_contra hno; push Not at hno
  choose q hq_ball M hM_cj hM_gt using fun n : ℕ ↦
    hno (min (r₀ / 2) ((n : ℝ) + 1)⁻¹) (lt_min (half_pos hr₀) (by positivity))
      ((Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hr₀.le))).trans hr₀_sub)
  have hq_lim : Tendsto q atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (Metric.mem_ball.mp (hq_ball n)).le.trans (min_le_right _ _))
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rcases (isCompact_closedBall (0 : E →L[ℝ] F') (K : ℝ)).isSeqCompact (fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_clarkeJacobian (Filter.mem_of_superset (isOpen_interior.mem_nhds
        (hr₀_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hr₀.le))
          (hq_ball n)))) interior_subset) hF (hM_cj n)) with ⟨M₀, -, φ, hφ, hM_lim⟩
  have hM₀_mem : M₀ ∈ clarkeJacobian F x := mem_clarkeJacobian_of_tendsto hU hF
    (hq_lim.comp hφ.tendsto_atTop) (fun k ↦ hM_cj (φ k)) hM_lim
  rw [hCJ, mem_singleton_iff] at hM₀_mem; subst hM₀_mem
  rcases ((tendsto_iff_norm_sub_tendsto_zero.mp hM_lim).eventually
    (Iio_mem_nhds hε)).exists with ⟨k, hk⟩
  exact (hM_gt (φ k)).not_ge hk.le

/-- In finite-dimensional real normed spaces, if `F : E → F'` is locally Lipschitz at `x` with
`clarkeJacobian F x = {L}`, then `HasStrictFDerivAt F L x`. -/
theorem hasStrictFDerivAt_of_clarkeJacobian_eq_singleton
    {F : E → F'} {K : ℝ≥0} {U : Set E} {x : E} {L : E →L[ℝ] F'}
    (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) (hCJ : clarkeJacobian F x = {L}) :
    HasStrictFDerivAt F L x := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  rcases exists_ball_clarkeJacobian_sub_le hU hF hCJ hε with ⟨r, hr, hr_sub, hM_bound⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff]
  refine ⟨(· ∈ Metric.ball x r), Metric.ball_mem_nhds x hr,
    (· ∈ Metric.ball x r), Metric.ball_mem_nhds x hr, fun {z} hz {y} hy ↦ ?_⟩
  dsimp only; rcases eq_or_ne y z with rfl | hyz
  · simp
  · rcases exists_dual_vector'' (𝕜 := ℝ) (F z - F y - L (z - y)) with ⟨ξ, hξ_norm, hξ_eq⟩
    let g : E → ℝ := ξ ∘ F; have hball_U : Metric.ball x r ⊆ U := hr_sub.trans interior_subset
    rcases exists_mem_openSegment_clarkeSubdiff_eq hyz (fun q hq ↦
        ⟨((‖ξ‖₊ * K : ℝ≥0) : ℝ), isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
          ⟨Metric.ball x r, Metric.isOpen_ball.mem_nhds ((convex_ball x r).segment_subset hy hz hq),
            ξ.lipschitzWith.lipschitzOnWith.comp (hF.mono hball_U) (mapsTo_univ F _)⟩⟩) with
      ⟨q, hq_open, η, hη_sub, hmv⟩
    have hq_ball : q ∈ Metric.ball x r :=
      (convex_ball x r).segment_subset hy hz (openSegment_subset_segment ℝ y z hq_open)
    rw [clarkeSubdiff_comp_eq_of_hasStrictFDerivAt (Metric.isOpen_ball.mem_nhds hq_ball)
      (hF.mono hball_U) (ξ.hasStrictFDerivAt (x := F q))] at hη_sub
    rcases hη_sub with ⟨M, hM_cj, rfl⟩
    have hsub_eq : ξ (F z - F y - L (z - y)) = ξ ((M - L) (z - y)) := by
      have h1 : g z - g y = (ξ.comp M) (z - y) := hmv
      dsimp only [g, Function.comp_apply, ContinuousLinearMap.comp_apply] at h1
      rw [map_sub, map_sub, h1, ← map_sub]; congr 1
    rw [← (by simpa using hξ_eq : ξ (F z - F y - L (z - y)) = ‖F z - F y - L (z - y)‖), hsub_eq]
    have hmul : ‖ξ‖ * ‖(M - L) (z - y)‖ ≤ 1 * (ε * ‖z - y‖) :=
      (mul_le_mul hξ_norm ((M - L).le_opNorm _) (norm_nonneg _) zero_le_one).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hM_bound q hq_ball M hM_cj) (norm_nonneg _)) zero_le_one)
    rw [one_mul] at hmul
    exact (le_abs_self _).trans ((ξ.le_opNorm _).trans hmul)

/-- In finite-dimensional real normed spaces, for `F : E → F'` locally Lipschitz at `x`,
`clarkeJacobian F x = {L}` iff `HasStrictFDerivAt F L x`. -/
theorem clarkeJacobian_eq_singleton_iff_hasStrictFDerivAt
    {F : E → F'} {x : E} {L : E →L[ℝ] F'}
    (hF : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U) :
    clarkeJacobian F x = {L} ↔ HasStrictFDerivAt F L x :=
  ⟨fun hCJ ↦ by
    rcases hF with ⟨K, U, hU, hlip⟩
    exact hasStrictFDerivAt_of_clarkeJacobian_eq_singleton hU hlip hCJ,
   fun hL ↦ hL.clarkeJacobian_eq_singleton⟩

/-- In finite-dimensional real normed spaces, for `F : E → F'` locally Lipschitz at `x`,
`z ↦ {F z}` is strictly protodifferentiable at `(x, F x)` iff `F` is strictly Fréchet
differentiable at `x`. -/
theorem isStrictlyProtodifferentiableAt_singleton_iff_hasStrictFDerivAt
    {F : E → F'} {x : E} (hF : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U) :
    IsStrictlyProtodifferentiableAt (fun z ↦ {F z}) x (F x) ↔
      ∃ L : E →L[ℝ] F', HasStrictFDerivAt F L x := by
  refine ⟨fun hproto ↦ ?_,
    fun ⟨L, hL⟩ ↦ isStrictlyProtodifferentiableAt_singleton_of_hasStrictFDerivAt hL⟩
  rcases hF with ⟨K, U, hU, hlip⟩
  have hmem_para : ∀ M ∈ bouligandJacobian F x, ∀ d : E,
      (d, M d) ∈ paratingentConeAt (SetValuedMap.graph (fun z ↦ {F z})) (x, F x) := by
    rintro M ⟨u, hux, hud, huf⟩ d; rw [mem_paratingentConeAt_iff_exists_seq]
    choose t ht_pos ht_lt ht_err using fun k : ℕ ↦
      exists_small_pos_secant_approx (d := d) (hud k) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) := squeeze_zero (fun k ↦ (ht_pos k).le)
      (fun k ↦ (ht_lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hv_lim : Tendsto (fun k ↦ (t k)⁻¹ • (F (u k + t k • d) - F (u k))) atTop (𝓝 (M d)) := by
      have hMd := ((ContinuousLinearMap.apply ℝ F' d).continuous.tendsto M).comp huf
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (norm_add_le
          ((t k)⁻¹ • (F (u k + t k • d) - F (u k)) - fderiv ℝ F (u k) d)
          (fderiv ℝ F (u k) d - M d)).trans' (by rw [sub_add_sub_cancel]) |>.trans
          (add_le_add (ht_err k).le le_rfl))
        (by simpa using hinv.add (tendsto_iff_norm_sub_tendsto_zero.mp hMd))
    exact ⟨fun k ↦ (u k, F (u k)), t, fun k ↦ (d, (t k)⁻¹ • (F (u k + t k • d) - F (u k))),
      fun _ ↦ rfl, hux.prodMk_nhds ((hlip.continuousOn.continuousAt hU).tendsto.comp hux),
      ht_pos, ht_lim, tendsto_const_nhds.prodMk_nhds hv_lim,
      fun k ↦ add_smul_inv_smul_sub (ht_pos k).ne' (F (u k)) (F (u k + t k • d))⟩
  rcases nonempty_bouligandJacobian hU hlip with ⟨L, hL⟩
  refine ⟨L, hasStrictFDerivAt_of_clarkeJacobian_eq_singleton hU hlip
    (by rw [clarkeJacobian_def, show bouligandJacobian F x = {L} from
      Subset.antisymm (fun M hM ↦ mem_singleton_iff.mpr (ContinuousLinearMap.ext fun d ↦ by
        have h1 :=
          posTangentConeAt_eq_strictGraphicalDeriv_of_isStrictlyProtodifferentiableAt hproto
        rw [graph_strictGraphicalDeriv] at h1
        have hsub := (posTangentConeSubmodule hproto).sub_mem
          ((mem_posTangentConeSubmodule_iff hproto).mpr (h1 ▸ hmem_para M hM d))
          ((mem_posTangentConeSubmodule_iff hproto).mpr (h1 ▸ hmem_para L hL d))
        rw [mem_posTangentConeSubmodule_iff] at hsub
        exact sub_eq_zero.mp (vertical_paratingent_eq_zero_of_lipschitzOnWith hU hlip
          (posTangentConeAt_subset_paratingentConeAt _ _ (by simpa [sub_self] using hsub)))))
      (singleton_subset_iff.mpr hL), convexHull_singleton])⟩

end FiniteDimSingleValued

/-! ### Positive and Negative Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness: `z ↦ {z ^ 2}` on `ℝ` is strictly protodifferentiable at `(0, 0)`. -/
theorem isStrictlyProtodifferentiableAt_sq_zero :
    IsStrictlyProtodifferentiableAt (fun z : ℝ ↦ {z ^ 2}) 0 0 := by
  have hderiv : HasStrictFDerivAt (fun z : ℝ ↦ z ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictDerivAt_pow 2 (0 : ℝ)).hasStrictFDerivAt
  simpa using isStrictlyProtodifferentiableAt_singleton_of_hasStrictFDerivAt hderiv

/-- Negative witness: `z ↦ {|z|}` on `ℝ` is not strictly protodifferentiable at `(0, 0)`. -/
theorem not_isStrictlyProtodifferentiableAt_abs_zero :
    ¬ IsStrictlyProtodifferentiableAt (fun z : ℝ ↦ {|z|}) 0 0 := by
  rw [isStrictlyProtodifferentiableAt_iff_paratingent_eq_clarkeRegular]; rintro ⟨-, heq⟩
  have hpara : ((1 : ℝ), (1 : ℝ)) ∈
      paratingentConeAt (SetValuedMap.graph (fun z : ℝ ↦ {|z|})) (0, 0) :=
    mem_paratingentConeAt_iff_exists_seq.mpr
      ⟨fun _ ↦ (0, 0), fun k ↦ ((k : ℝ) + 1)⁻¹, fun _ ↦ (1, 1),
        fun _ ↦ by simp [SetValuedMap.mem_graph_iff], tendsto_const_nhds,
        fun _ ↦ by positivity,
        by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        tendsto_const_nhds, fun k ↦ by
          rw [SetValuedMap.mem_graph_iff, Set.mem_singleton_iff]
          simp [abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]⟩
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
  have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  rcases (mem_clarkeRegularTangentConeAt_iff_forall_seq.mp (heq ▸ hpara)) (fun k ↦ (-t k, t k)) t
      (fun k ↦ by simp [SetValuedMap.mem_graph_iff, abs_neg, abs_of_pos (ht_pos k)])
      (by simpa using ht_lim.neg.prodMk_nhds ht_lim) ht_pos ht_lim with ⟨wSeq, hw_lim, hw_mem⟩
  have hw1 : Tendsto (fun k ↦ (wSeq k).1) atTop (𝓝 1) :=
    (continuous_fst.tendsto ((1 : ℝ), (1 : ℝ))).comp hw_lim
  have hw2 : Tendsto (fun k ↦ (wSeq k).2) atTop (𝓝 1) :=
    (continuous_snd.tendsto ((1 : ℝ), (1 : ℝ))).comp hw_lim
  have hconst : (fun k ↦ |(wSeq k).1 - 1| - (1 + (wSeq k).2)) = fun _ ↦ (0 : ℝ) := by
    ext k; have hmk := hw_mem k
    simp only [SetValuedMap.mem_graph_iff, Set.mem_singleton_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hmk
    rw [show -t k + t k * (wSeq k).1 = t k * ((wSeq k).1 - 1) by ring,
      show t k + t k * (wSeq k).2 = t k * (1 + (wSeq k).2) by ring,
      abs_mul, abs_of_pos (ht_pos k)] at hmk
    have heq' := mul_left_cancel₀ (ht_pos k).ne' hmk; linarith
  have h02 := tendsto_nhds_unique
    (by rw [hconst]; exact tendsto_const_nhds :
      Tendsto (fun k ↦ |(wSeq k).1 - 1| - (1 + (wSeq k).2)) atTop (𝓝 (0 : ℝ)))
    (by convert (hw1.sub tendsto_const_nhds).abs.sub (tendsto_const_nhds.add hw2) using 2
        norm_num : Tendsto (fun k ↦ |(wSeq k).1 - 1| - (1 + (wSeq k).2)) atTop (𝓝 (-2 : ℝ)))
  norm_num at h02

/-- Separation witness: `Set.Ici : ℝ → Set ℝ` is protodifferentiable at `(0, 0)`, yet fails
strict protodifferentiability at `(0, 0)`. -/
theorem not_isStrictlyProtodifferentiableAt_Ici_zero :
    ¬ IsStrictlyProtodifferentiableAt Set.Ici (0 : ℝ) 0 := by
  intro hstrict
  obtain ⟨M, hM⟩ := isSubmodule_posTangentConeAt_of_isStrictlyProtodifferentiableAt hstrict
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ posTangentConeAt (SetValuedMap.graph Set.Ici) (0, 0) := by
    rw [← graph_graphicalDeriv, SetValuedMap.mem_graph_iff, graphicalDeriv_Ici_zero 0, mem_Ici]
    exact zero_le_one
  have h0neg1 : -((0 : ℝ), (1 : ℝ)) ∈ posTangentConeAt (SetValuedMap.graph Set.Ici) (0, 0) := by
    rw [← hM] at h01 ⊢; exact M.neg_mem h01
  rw [Prod.neg_mk, neg_zero, ← graph_graphicalDeriv, SetValuedMap.mem_graph_iff,
    graphicalDeriv_Ici_zero 0, mem_Ici] at h0neg1
  norm_num at h0neg1

/-- Genuinely multivalued positive witness: `z ↦ {p : ℝ × ℝ | p.1 = z}` has linear-subspace graph
and is strictly protodifferentiable at `(0, (0, 0))`. -/
theorem isStrictlyProtodifferentiableAt_diag_prod_zero :
    IsStrictlyProtodifferentiableAt (fun z : ℝ ↦ {p : ℝ × ℝ | p.1 = z}) 0 (0, 0) := by
  rw [isStrictlyProtodifferentiableAt_iff_seq]
  refine ⟨rfl, fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 ↦
      mem_paratingentConeAt_graph_of_tendsto_secant h1 h2 h3 h4 h5 h6 h7 h8, ?_⟩
  intro u v huv xSeq ySeq t hxySeq _ _ ht_pos _
  rcases mem_paratingentConeAt_iff_exists_seq.mp huv with
    ⟨pSeq, sSeq, wSeq, hpSeq, _, hs_pos, _, hw_lim, hp'Seq⟩
  have hv1_eq : v.1 = u := tendsto_nhds_unique
    (((continuous_fst.tendsto v).comp ((continuous_snd.tendsto (u, v)).comp hw_lim)).congr
      fun k ↦ by
        dsimp only [Function.comp_apply]
        have h1 : (pSeq k).2.1 = (pSeq k).1 := hpSeq k
        have h2 : (pSeq k).2.1 + sSeq k * (wSeq k).2.1 = (pSeq k).1 + sSeq k * (wSeq k).1 :=
          hp'Seq k
        exact mul_left_cancel₀ (hs_pos k).ne' (by linarith))
    ((continuous_fst.tendsto (u, v)).comp hw_lim)
  refine ⟨fun k ↦ xSeq k + t k * u, fun k ↦ (xSeq k + t k * u, (ySeq k).2 + t k * v.2),
    fun _ ↦ rfl,
    tendsto_const_nhds.congr fun k ↦ (inv_smul_add_smul_sub (ht_pos k).ne' (xSeq k) u).symm,
    tendsto_const_nhds.congr fun k ↦ by
      ext
      · simp [show (ySeq k).1 = xSeq k from hxySeq k, hv1_eq, inv_mul_cancel_left₀ (ht_pos k).ne']
      · simp [inv_mul_cancel_left₀ (ht_pos k).ne']⟩
end Witnesses
end SingleValued
end VariationalAnalysis
