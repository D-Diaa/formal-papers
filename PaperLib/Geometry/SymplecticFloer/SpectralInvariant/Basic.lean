module

public import PaperLib.Geometry.SymplecticFloer.ActionFiltration

/-!
# Homology Spectral Invariants on Novikov Modules

This module develops abstract Viterbo--Schwarz--Oh spectral invariants on the homology of
square-zero differentials on completed Novikov modules `TauCeti.NovikovModule R F`: persistence
threshold characterizations, finite-boundary-depth nondegeneracy, non-Archimedean ultrametric laws,
constant potential-shift equivariance, and a `[Nontrivial]` separating witness showing strict
inequality between chain action level and homology spectral invariant.

## Main declarations

- `TauCeti.NovikovModule.spectralInvariant`,
  `TauCeti.NovikovModule.spectralInvariant_le_of_mem_range_filteredToHomology`,
  `TauCeti.NovikovModule.mem_range_filteredToHomology_of_spectralInvariant_lt`,
  `TauCeti.NovikovModule.bot_lt_spectralInvariant_of_hasBoundaryDepthBound`,
  `TauCeti.NovikovModule.spectralInvariant_eq_bot_iff_of_hasBoundaryDepthBound`:
  homology spectral invariants, persistence thresholds, and finite-boundary-depth nondegeneracy.
- `TauCeti.NovikovModule.spectralInvariant_neg`, `TauCeti.NovikovModule.spectralInvariant_add_le`,
  `TauCeti.NovikovModule.spectralInvariant_add_eq_max_of_ne`,
  `TauCeti.NovikovModule.potentialShiftEquiv`, `TauCeti.NovikovModule.potentialShiftDifferential`,
  `TauCeti.NovikovModule.potentialShiftHomologyEquiv`,
  `TauCeti.NovikovModule.spectralInvariant_potentialShiftDifferential`:
  ultrametric homology laws and potential constant-shift equivariance.
- `TauCeti.NovikovModule.finThreePotential`, `TauCeti.NovikovModule.finThreeDifferential`,
  `TauCeti.NovikovModule.exists_cycle_spectralInvariant_lt_actionLevel`:
  `[Nontrivial]` separating witness.
-/

public section

noncomputable section

namespace TauCeti.NovikovModule

section SpectralBasic

variable {R S : Type*} [Ring R] {F : S → ℝ}

/-- The **spectral invariant** $\rho(d, F; \alpha) = \inf\{\ell_F(z) \mid z \in \ker d,\; [z] =
\alpha\}$ of a homology class $\alpha \in H(d) = \ker(d) / \mathrm{im}(d)$ on `NovikovModule R F`.
-/
def spectralInvariant (d : NovikovModule R F →ₗ[R] NovikovModule R F) (hd : d ∘ₗ d = 0)
    (α : d.homology hd) : EReal :=
  sInf {l : EReal | ∃ z : LinearMap.ker d, d.homologyπ hd z = α ∧ l = actionLevel z.val}

/-- Definitional characterization of `spectralInvariant`. -/
theorem spectralInvariant_def (d : NovikovModule R F →ₗ[R] NovikovModule R F) (hd : d ∘ₗ d = 0)
    (α : d.homology hd) :
    spectralInvariant d hd α =
      sInf {l : EReal | ∃ z : LinearMap.ker d, d.homologyπ hd z = α ∧ l = actionLevel z.val} := by
  rfl

/-- Every cycle representative $z \in \ker d$ upper-bounds `spectralInvariant d hd α`. -/
theorem spectralInvariant_le_actionLevel {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    (hd : d ∘ₗ d = 0) (z : LinearMap.ker d) :
    spectralInvariant d hd (d.homologyπ hd z) ≤ actionLevel z.val :=
  sInf_le ⟨z, rfl, rfl⟩

/-- Any cycle $z \in \ker d$ representing $\alpha$ upper-bounds `spectralInvariant d hd α`. -/
theorem spectralInvariant_le_actionLevel_of_eq {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    {hd : d ∘ₗ d = 0} {z : LinearMap.ker d} {α : d.homology hd} (hz : d.homologyπ hd z = α) :
    spectralInvariant d hd α ≤ actionLevel z.val :=
  hz ▸ spectralInvariant_le_actionLevel hd z

/-- If `spectralInvariant d hd α < u`, some cycle representing $\alpha$ has action level $< u$. -/
theorem exists_homologyπ_eq_and_actionLevel_lt {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    {hd : d ∘ₗ d = 0} {α : d.homology hd} {u : EReal} (h : spectralInvariant d hd α < u) :
    ∃ z : LinearMap.ker d, d.homologyπ hd z = α ∧ actionLevel z.val < u := by
  obtain ⟨_, ⟨z, rfl, rfl⟩, hlt⟩ := sInf_lt_iff.mp h
  exact ⟨z, rfl, hlt⟩

/-- The spectral invariant of the zero homology class is `⊥` ($-\infty$). -/
@[simp, grind =]
theorem spectralInvariant_zero (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    (hd : d ∘ₗ d = 0) : spectralInvariant d hd 0 = ⊥ :=
  eq_bot_iff.mpr <|
    (spectralInvariant_le_actionLevel_of_eq (z := 0) (map_zero (d.homologyπ hd))).trans
      actionLevel_zero.le

/-- Every homology class $\alpha \in H(d)$ has spectral invariant strictly below `⊤` ($+\infty$). -/
theorem spectralInvariant_lt_top (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    (hd : d ∘ₗ d = 0) (α : d.homology hd) : spectralInvariant d hd α < ⊤ := by
  obtain ⟨z, rfl⟩ := d.homologyπ_surjective hd α
  exact (spectralInvariant_le_actionLevel hd z).trans_lt (actionLevel_lt_top z.val)

/-- No homology class has spectral invariant equal to `⊤` ($+\infty$). -/
theorem spectralInvariant_ne_top (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    (hd : d ∘ₗ d = 0) (α : d.homology hd) : spectralInvariant d hd α ≠ ⊤ :=
  (spectralInvariant_lt_top d hd α).ne

/-- Persistence upper bound: $\alpha \in \mathrm{im}(\iota_c) \implies \rho(d, F; \alpha) \le c$. -/
theorem spectralInvariant_le_of_mem_range_filteredToHomology
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {hd : d ∘ₗ d = 0} {c : ℝ}
    {α : d.homology hd} (hα : α ∈ LinearMap.range (filteredToHomology hd c)) :
    spectralInvariant d hd α ≤ (c : EReal) := by
  obtain ⟨β, rfl⟩ := hα
  obtain ⟨z, rfl⟩ := filteredHomologyMk_surjective d c β
  rw [filteredHomologyMk_apply, filteredToHomology_mk, ← LinearMap.homologyπ_apply]
  exact (spectralInvariant_le_actionLevel hd ⟨z.1, z.2.1⟩).trans (actionLevel_le_coe_iff.mpr z.2.2)

/-- Persistence threshold witness: $\rho(d, F; \alpha) < c$ implies
$\alpha \in \mathrm{im}(\iota_c)$. -/
theorem mem_range_filteredToHomology_of_spectralInvariant_lt
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {hd : d ∘ₗ d = 0} {c : ℝ}
    {α : d.homology hd} (hα : spectralInvariant d hd α < (c : EReal)) :
    α ∈ LinearMap.range (filteredToHomology hd c) := by
  obtain ⟨z, rfl, hz⟩ := exists_homologyπ_eq_and_actionLevel_lt hα
  exact ⟨filteredHomologyMk d c ⟨z.1, ⟨z.2, actionLevel_le_coe_iff.mp hz.le⟩⟩, by simp⟩

/-- Persistence-filtration infimum formula for `spectralInvariant`. -/
theorem spectralInvariant_eq_sInf_mem_range_filteredToHomology
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (hd : d ∘ₗ d = 0) (α : d.homology hd) :
    spectralInvariant d hd α =
      sInf ((fun c : ℝ ↦ (c : EReal)) ''
        {c : ℝ | α ∈ LinearMap.range (filteredToHomology hd c)}) := by
  refine le_antisymm (le_sInf_iff.mpr ?_) (EReal.le_of_forall_lt_iff_le.mp fun c hc ↦
    sInf_le ⟨c, mem_range_filteredToHomology_of_spectralInvariant_lt hc, rfl⟩)
  rintro _ ⟨c, hc, rfl⟩
  exact spectralInvariant_le_of_mem_range_filteredToHomology hc

/-- **Nondegeneracy under finite boundary depth.** If $d$ preserves the action filtration and admits
a uniform boundary-depth bound $\delta \ge 0$, every $\alpha \neq 0$ satisfies
$-\infty < \rho(d, F; \alpha)$. -/
theorem bot_lt_spectralInvariant_of_hasBoundaryDepthBound
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {hd : d ∘ₗ d = 0}
    (hfilt : PreservesActionFiltration d) {δ : ℝ} (hδ : HasBoundaryDepthBound d δ)
    {α : d.homology hd} (hα : α ≠ 0) : ⊥ < spectralInvariant d hd α := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  obtain ⟨z₀, rfl⟩ := d.homologyπ_surjective hd α
  refine hα ((d.homologyπ_eq_zero_iff hd z₀).mpr ?_)
  refine mem_range_of_approx_of_hasBoundaryDepthBound hfilt hδ fun C ↦ ?_
  obtain ⟨z, hz_eq, hz_lt⟩ := exists_homologyπ_eq_and_actionLevel_lt (hbot ▸ EReal.bot_lt_coe C)
  have hdiff : ((z₀ - z : LinearMap.ker d) : NovikovModule R F) ∈ LinearMap.range d :=
    (d.homologyπ_eq_zero_iff hd (z₀ - z)).mp (by rw [map_sub, hz_eq, sub_self])
  refine ⟨z₀.val - z.val, hdiff, ?_⟩
  rw [sub_sub_cancel]
  exact actionLevel_le_coe_iff.mp hz_lt.le

/-- Under `HasBoundaryDepthBound d δ`, $\rho(d, F; \alpha) = \bot \iff \alpha = 0$. -/
theorem spectralInvariant_eq_bot_iff_of_hasBoundaryDepthBound
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {hd : d ∘ₗ d = 0}
    (hfilt : PreservesActionFiltration d) {δ : ℝ} (hδ : HasBoundaryDepthBound d δ)
    {α : d.homology hd} : spectralInvariant d hd α = ⊥ ↔ α = 0 :=
  ⟨fun h ↦ by_contra fun hne ↦
      (bot_lt_spectralInvariant_of_hasBoundaryDepthBound hfilt hδ hne).ne' h,
   fun h ↦ h ▸ spectralInvariant_zero d hd⟩

/-- Under `boundaryDepth d < ⊤`, every $\alpha \neq 0$ satisfies $-\infty < \rho(d, F; \alpha) <
+\infty$. -/
theorem bot_lt_and_lt_top_spectralInvariant_of_boundaryDepth_lt_top
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {hd : d ∘ₗ d = 0}
    (hfilt : PreservesActionFiltration d) (hβ : boundaryDepth d < ⊤)
    {α : d.homology hd} (hα : α ≠ 0) :
    ⊥ < spectralInvariant d hd α ∧ spectralInvariant d hd α < ⊤ :=
  let ⟨_, hδ⟩ := boundaryDepth_lt_top_iff.mp hβ
  ⟨bot_lt_spectralInvariant_of_hasBoundaryDepthBound hfilt hδ hα, spectralInvariant_lt_top d hd α⟩

/-- Under `boundaryDepth d < ⊤`, $\rho(d, F; \alpha) = \bot \iff \alpha = 0$. -/
theorem spectralInvariant_eq_bot_iff_of_boundaryDepth_lt_top
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {hd : d ∘ₗ d = 0}
    (hfilt : PreservesActionFiltration d) (hβ : boundaryDepth d < ⊤) {α : d.homology hd} :
    spectralInvariant d hd α = ⊥ ↔ α = 0 :=
  let ⟨_, hδ⟩ := boundaryDepth_lt_top_iff.mp hβ
  spectralInvariant_eq_bot_iff_of_hasBoundaryDepthBound hfilt hδ

/-- Every nonzero homology class under finite boundary depth attains a finite real value. -/
theorem exists_coe_eq_spectralInvariant_of_hasBoundaryDepthBound
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} {hd : d ∘ₗ d = 0}
    (hfilt : PreservesActionFiltration d) {δ : ℝ} (hδ : HasBoundaryDepthBound d δ)
    {α : d.homology hd} (hα : α ≠ 0) : ∃ r : ℝ, spectralInvariant d hd α = (r : EReal) := by
  have hbot := (bot_lt_spectralInvariant_of_hasBoundaryDepthBound hfilt hδ hα).ne'
  lift spectralInvariant d hd α to ℝ using ⟨spectralInvariant_ne_top d hd α, hbot⟩ with r
  exact ⟨r, rfl⟩

/-- Negation invariance $\rho(d, F; -\alpha) = \rho(d, F; \alpha)$. -/
@[simp, grind =]
theorem spectralInvariant_neg (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    (hd : d ∘ₗ d = 0) (α : d.homology hd) :
    spectralInvariant d hd (-α) = spectralInvariant d hd α := by
  have hle (β : d.homology hd) : spectralInvariant d hd (-β) ≤ spectralInvariant d hd β := by
    rw [spectralInvariant_def d hd β, le_sInf_iff]
    rintro _ ⟨z, rfl, rfl⟩
    rw [← map_neg]
    exact (spectralInvariant_le_actionLevel hd (-z)).trans (actionLevel_neg z.val).le
  exact le_antisymm (hle α) (by simpa only [neg_neg] using hle (-α))

/-- Non-Archimedean triangle inequality $\rho(d, F; \alpha + \beta) \le \max(\rho(d, F; \alpha),
\rho(d, F; \beta))$. -/
theorem spectralInvariant_add_le (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    (hd : d ∘ₗ d = 0) (α β : d.homology hd) :
    spectralInvariant d hd (α + β) ≤
      max (spectralInvariant d hd α) (spectralInvariant d hd β) := by
  refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
  rw [max_lt_iff] at hu
  obtain ⟨z₁, rfl, hz₁⟩ := exists_homologyπ_eq_and_actionLevel_lt hu.1
  obtain ⟨z₂, rfl, hz₂⟩ := exists_homologyπ_eq_and_actionLevel_lt hu.2
  rw [← map_add]
  exact (spectralInvariant_le_actionLevel hd (z₁ + z₂)).trans
    ((actionLevel_add_le z₁.val z₂.val).trans (max_le hz₁.le hz₂.le))

/-- Non-Archimedean difference inequality $\rho(d, F; \alpha - \beta) \le \max(\rho(d, F; \alpha),
\rho(d, F; \beta))$. -/
theorem spectralInvariant_sub_le (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    (hd : d ∘ₗ d = 0) (α β : d.homology hd) :
    spectralInvariant d hd (α - β) ≤
      max (spectralInvariant d hd α) (spectralInvariant d hd β) := by
  rw [sub_eq_add_neg, ← spectralInvariant_neg d hd β]
  exact spectralInvariant_add_le d hd α (-β)

/-- Strict ultrametric equality $\rho(d, F; \alpha + \beta) = \max(\rho(d, F; \alpha),
\rho(d, F; \beta))$ when $\rho(d, F; \alpha) \neq \rho(d, F; \beta)$. -/
theorem spectralInvariant_add_eq_max_of_ne {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    {hd : d ∘ₗ d = 0} {α β : d.homology hd}
    (hne : spectralInvariant d hd α ≠ spectralInvariant d hd β) :
    spectralInvariant d hd (α + β) =
      max (spectralInvariant d hd α) (spectralInvariant d hd β) := by
  have hleft {x y : d.homology hd} (hlt : spectralInvariant d hd y < spectralInvariant d hd x) :
      spectralInvariant d hd (x + y) = spectralInvariant d hd x := by
    refine le_antisymm ((spectralInvariant_add_le d hd x y).trans (max_eq_left hlt.le).le) ?_
    rcases le_max_iff.mp (add_sub_cancel_right x y ▸ spectralInvariant_sub_le d hd (x + y) y) with
      hxy | hy
    · exact hxy
    · exact absurd hy hlt.not_ge
  rcases hne.lt_or_gt with hlt | hgt
  · rw [add_comm, max_comm, hleft hlt, max_eq_left hlt.le]
  · rw [hleft hgt, max_eq_left hgt.le]

/-- Ground-ring scalar multiplication satisfies $\rho(d, F; r \cdot \alpha) \le \rho(d, F; \alpha)$.
-/
theorem spectralInvariant_smul_le (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    (hd : d ∘ₗ d = 0) (r : R) (α : d.homology hd) :
    spectralInvariant d hd (r • α) ≤ spectralInvariant d hd α := by
  rw [spectralInvariant_def d hd α, le_sInf_iff]
  rintro _ ⟨z, rfl, rfl⟩
  rw [← map_smul]
  exact (spectralInvariant_le_actionLevel hd (r • z)).trans (actionLevel_smul_le r z.val)

/-- Canonical $R$-linear equivalence $\mathrm{Nov}_R(F) \simeq_R \mathrm{Nov}_R(F + k)$ induced by
translating the potential $F$ by a constant $k \in \mathbb{R}$. -/
def potentialShiftEquiv (k : ℝ) :
    NovikovModule R F ≃ₗ[R] NovikovModule R (fun s ↦ F s + k) where
  toFun a := ⟨a.val, mem_iff.mpr fun C ↦
    (mem_iff.mp a.property (C - k)).subset fun _ hs ↦ ⟨hs.1, by linarith [hs.2]⟩⟩
  invFun a := ⟨a.val, mem_iff.mpr fun C ↦
    (mem_iff.mp a.property (C + k)).subset fun _ hs ↦ ⟨hs.1, by linarith [hs.2]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying coefficient function of `potentialShiftEquiv k a` equals `a.val`. -/
@[simp, grind =]
theorem potentialShiftEquiv_apply_val (k : ℝ) (a : NovikovModule R F) :
    (potentialShiftEquiv k a).val = a.val := by rfl

/-- Underlying coefficient function of `(potentialShiftEquiv k).symm a` equals `a.val`. -/
@[simp, grind =]
theorem potentialShiftEquiv_symm_apply_val (k : ℝ) (a : NovikovModule R (fun s ↦ F s + k)) :
    ((potentialShiftEquiv (R := R) (F := F) k).symm a).val = a.val := by rfl

/-- Constant potential translation shifts `actionLevel` by $(k : \overline{\mathbb{R}})$. -/
@[simp, grind =]
theorem actionLevel_potentialShiftEquiv (k : ℝ) (a : NovikovModule R F) :
    actionLevel (potentialShiftEquiv k a) = actionLevel a + (k : EReal) := by
  by_cases ha : a = 0
  · subst ha; rw [map_zero, actionLevel_zero, actionLevel_zero, EReal.bot_add]
  · have hka : potentialShiftEquiv k a ≠ 0 :=
      fun h0 ↦ ha ((potentialShiftEquiv k).injective (h0.trans (map_zero _).symm))
    obtain ⟨s₀, hs₀, hlev⟩ := exists_mem_support_actionLevel_eq ha
    obtain ⟨s₁, hs₁, hlevk⟩ := exists_mem_support_actionLevel_eq hka
    refine le_antisymm ?_ ?_
    · rw [hlevk, EReal.coe_add]
      exact add_le_add (le_actionLevel_of_ne_zero (a := a) hs₁) le_rfl
    · rw [hlev, ← EReal.coe_add]
      exact le_actionLevel_of_ne_zero (a := potentialShiftEquiv k a) hs₀

/-- The inverse potential shift subtracts $(k : \overline{\mathbb{R}})$ from `actionLevel`. -/
@[simp, grind =]
theorem actionLevel_potentialShiftEquiv_symm (k : ℝ) (a : NovikovModule R (fun s ↦ F s + k)) :
    actionLevel ((potentialShiftEquiv (R := R) (F := F) k).symm a) =
      actionLevel a - (k : EReal) := by
  have h := actionLevel_potentialShiftEquiv k ((potentialShiftEquiv (R := R) (F := F) k).symm a)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, EReal.add_sub_cancel_right]

/-- An endomorphism $d$ transported across `potentialShiftEquiv k` to $\mathrm{Nov}_R(F + k)$. -/
def potentialShiftDifferential (k : ℝ) (d : NovikovModule R F →ₗ[R] NovikovModule R F) :
    NovikovModule R (fun s ↦ F s + k) →ₗ[R] NovikovModule R (fun s ↦ F s + k) :=
  (potentialShiftEquiv k).toLinearMap ∘ₗ d ∘ₗ (potentialShiftEquiv k).symm.toLinearMap

/-- Definitional characterization of `potentialShiftDifferential`. -/
theorem potentialShiftDifferential_def (k : ℝ) (d : NovikovModule R F →ₗ[R] NovikovModule R F) :
    potentialShiftDifferential k d =
      (potentialShiftEquiv k).toLinearMap ∘ₗ d ∘ₗ (potentialShiftEquiv k).symm.toLinearMap := by
  rfl

/-- Underlying coefficient function of `potentialShiftDifferential k d a`. -/
@[simp, grind =]
theorem potentialShiftDifferential_apply_val (k : ℝ)
    (d : NovikovModule R F →ₗ[R] NovikovModule R F) (a : NovikovModule R (fun s ↦ F s + k)) :
    (potentialShiftDifferential k d a).val =
      (d ((potentialShiftEquiv (R := R) (F := F) k).symm a)).val := by rfl

/-- Transporting a square-zero endomorphism along `potentialShiftEquiv k` preserves $d \circ d = 0$.
-/
theorem potentialShiftDifferential_comp_self (k : ℝ)
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0) :
    potentialShiftDifferential k d ∘ₗ potentialShiftDifferential k d = 0 := by
  ext a
  simp only [potentialShiftDifferential_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.zero_apply]
  have hdd : d (d ((potentialShiftEquiv k).symm a)) = 0 := congr($hd _)
  rw [hdd, map_zero]

/-- Intertwining identity between `d` and `potentialShiftDifferential k d` via
`potentialShiftEquiv k`. -/
theorem potentialShiftEquiv_comp_eq (k : ℝ) (d : NovikovModule R F →ₗ[R] NovikovModule R F) :
    (potentialShiftEquiv k).toLinearMap ∘ₗ d =
      potentialShiftDifferential k d ∘ₗ (potentialShiftEquiv k).toLinearMap := by
  ext a; simp [potentialShiftDifferential_def]

/-- Transport along a constant potential shift preserves and reflects `PreservesActionFiltration`.
-/
theorem preservesActionFiltration_potentialShiftDifferential_iff (k : ℝ)
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} :
    PreservesActionFiltration (potentialShiftDifferential k d) ↔ PreservesActionFiltration d := by
  simp only [preservesActionFiltration_iff_shiftsActionBy_zero, shiftsActionBy_iff_actionLevel_le,
    EReal.coe_zero, add_zero]
  constructor
  · intro hk a
    have h := hk (potentialShiftEquiv k a)
    have heq : potentialShiftDifferential k d (potentialShiftEquiv k a) =
        potentialShiftEquiv k (d a) := congr($(potentialShiftEquiv_comp_eq k d) a)
    rw [heq, actionLevel_potentialShiftEquiv, actionLevel_potentialShiftEquiv] at h
    exact (EReal.addLECancellable_coe k).add_le_add_iff_right.mp h
  · intro hd' a
    have heq : potentialShiftDifferential k d a =
        potentialShiftEquiv k (d ((potentialShiftEquiv k).symm a)) := by
      rw [potentialShiftDifferential_def]; rfl
    rw [heq, actionLevel_potentialShiftEquiv]
    have h := hd' ((potentialShiftEquiv k).symm a)
    rw [actionLevel_potentialShiftEquiv_symm] at h
    exact (add_le_add h le_rfl).trans_eq EReal.sub_add_cancel

/-- Canonical homology equivalence induced by `potentialShiftEquiv k`. -/
def potentialShiftHomologyEquiv (k : ℝ)
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0) :
    d.homology hd ≃ₗ[R]
      (potentialShiftDifferential k d).homology (potentialShiftDifferential_comp_self k hd) :=
  (potentialShiftEquiv k).homologyEquiv hd (potentialShiftDifferential_comp_self k hd)
    (potentialShiftEquiv_comp_eq k d)

/-- Evaluation of `potentialShiftHomologyEquiv` on the quotient class of a cycle. -/
@[simp, grind =]
theorem potentialShiftHomologyEquiv_mk (k : ℝ)
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0) (z : LinearMap.ker d) :
    potentialShiftHomologyEquiv k hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨potentialShiftEquiv k z, LinearMap.map_mem_ker_of_comp_eq _
        (potentialShiftEquiv_comp_eq k d) z.2⟩ := by
  exact LinearEquiv.homologyEquiv_mk (potentialShiftEquiv k) hd
    (potentialShiftDifferential_comp_self k hd) (potentialShiftEquiv_comp_eq k d) z

/-- **Potential constant-shift equivariance of spectral invariants:**
$\rho(d, F + k; \alpha) = \rho(d, F; \alpha) + (k : \overline{\mathbb{R}})$. -/
@[simp, grind =]
theorem spectralInvariant_potentialShiftDifferential (k : ℝ)
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0) (α : d.homology hd) :
    spectralInvariant (potentialShiftDifferential k d)
        (potentialShiftDifferential_comp_self k hd) (potentialShiftHomologyEquiv k hd α) =
      spectralInvariant d hd α + (k : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro M hM
    rw [← EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot k)) (.inl (EReal.coe_ne_top k)),
      ← EReal.coe_sub] at hM
    obtain ⟨z, rfl, hz⟩ := exists_homologyπ_eq_and_actionLevel_lt hM
    rw [LinearMap.homologyπ_apply, potentialShiftHomologyEquiv_mk, ← LinearMap.homologyπ_apply]
    refine (spectralInvariant_le_actionLevel _ _).trans ?_
    rw [actionLevel_potentialShiftEquiv]
    exact (add_le_add hz.le le_rfl).trans_eq (by norm_cast; ring)
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro M hM
    obtain ⟨w, hw_eq, hw_lt⟩ := exists_homologyπ_eq_and_actionLevel_lt hM
    let z : LinearMap.ker d := ⟨(potentialShiftEquiv k).symm w.val, LinearMap.mem_ker.mpr <| by
      apply (potentialShiftEquiv k).injective
      have hcomm := congr($(potentialShiftEquiv_comp_eq k d) ((potentialShiftEquiv k).symm w.val))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply] at hcomm
      rw [map_zero, hcomm, LinearMap.mem_ker.mp w.2]⟩
    have hz_eq : d.homologyπ hd z = α := by
      apply (potentialShiftHomologyEquiv k hd).injective
      rw [LinearMap.homologyπ_apply, potentialShiftHomologyEquiv_mk, ← hw_eq,
        LinearMap.homologyπ_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearEquiv.apply_symm_apply _ _))
    have hlev := spectralInvariant_le_actionLevel_of_eq hz_eq
    rw [show actionLevel z.val = actionLevel w.val - (k : EReal) from
      actionLevel_potentialShiftEquiv_symm k w.val] at hlev
    exact (add_le_add hlev le_rfl).trans (EReal.sub_add_cancel.trans_le hw_lt.le)

end SpectralBasic

section SpectralWitness

variable {R : Type*} [Ring R]

/-- Three-point potential $F \colon \mathrm{Fin}\,3 \to \mathbb{R}$ sending $i \mapsto i$. -/
def finThreePotential : Fin 3 → ℝ := fun i ↦ (i.val : ℝ)

/-- Evaluation of `finThreePotential` at `i : Fin 3`. -/
@[simp, grind =]
theorem finThreePotential_apply (i : Fin 3) : finThreePotential i = (i.val : ℝ) := by rfl

variable (R) in
/-- Filtration-preserving square-zero differential on `NovikovModule R finThreePotential` sending
generator `2` (action `2`) to generator `1` (action `1`). -/
def finThreeDifferential :
    NovikovModule R finThreePotential →ₗ[R] NovikovModule R finThreePotential where
  toFun a := single 1 (a.val 2)
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Coefficient evaluation of `finThreeDifferential R a` at `i : Fin 3`. -/
@[simp, grind =]
theorem finThreeDifferential_apply_val (a : NovikovModule R finThreePotential) (i : Fin 3) :
    (finThreeDifferential R a).val i = if i = 1 then a.val 2 else 0 := by
  fin_cases i <;> simp [finThreeDifferential]

/-- The witness endomorphism `finThreeDifferential R` is square-zero. -/
theorem finThreeDifferential_comp_self :
    finThreeDifferential R ∘ₗ finThreeDifferential R = 0 := by ext a i; fin_cases i <;> simp

/-- Over any `[Nontrivial R]`, the cycle `single 0 1 + single 1 1` for `finThreeDifferential R` has
chain action level `1`, whereas its nonzero homology class has finite spectral invariant `0`. -/
theorem exists_cycle_spectralInvariant_lt_actionLevel [Nontrivial R] :
    ∃ z : LinearMap.ker (finThreeDifferential R),
      (finThreeDifferential R).homologyπ (finThreeDifferential_comp_self (R := R)) z ≠ 0 ∧
        spectralInvariant (finThreeDifferential R) (finThreeDifferential_comp_self (R := R))
          ((finThreeDifferential R).homologyπ (finThreeDifferential_comp_self (R := R)) z) = 0 ∧
        actionLevel z.val = 1 := by
  let z₁ : LinearMap.ker (finThreeDifferential R) :=
    ⟨single 0 1 + single 1 1, LinearMap.mem_ker.mpr (by ext i; fin_cases i <;> simp)⟩
  let z₀ : LinearMap.ker (finThreeDifferential R) :=
    ⟨single 0 1, LinearMap.mem_ker.mpr (by ext i; fin_cases i <;> simp)⟩
  have hclass_eq : (finThreeDifferential R).homologyπ finThreeDifferential_comp_self z₁ =
      (finThreeDifferential R).homologyπ finThreeDifferential_comp_self z₀ := by
    rw [LinearMap.homologyπ_apply, LinearMap.homologyπ_apply, Submodule.Quotient.eq,
      LinearMap.mem_boundariesInKer]
    exact ⟨single 2 1, by ext i; fin_cases i <;> simp [z₁, z₀]⟩
  have hne0 : (finThreeDifferential R).homologyπ finThreeDifferential_comp_self z₁ ≠ 0 := by
    rw [hclass_eq, ne_eq, LinearMap.homologyπ_eq_zero_iff]
    rintro ⟨w, hw⟩
    have hw0 := congrArg (fun u ↦ u.val 0) hw
    simp [z₀] at hw0
  have hspec_le : spectralInvariant (finThreeDifferential R) finThreeDifferential_comp_self
      ((finThreeDifferential R).homologyπ finThreeDifferential_comp_self z₁) ≤ 0 := by
    rw [hclass_eq]
    exact (spectralInvariant_le_actionLevel _ z₀).trans
      (by simp [z₀, actionLevel_single (0 : Fin 3) one_ne_zero])
  have hspec_ge : (0 : EReal) ≤ spectralInvariant (finThreeDifferential R)
      finThreeDifferential_comp_self
      ((finThreeDifferential R).homologyπ finThreeDifferential_comp_self z₁) := by
    rw [spectralInvariant_def, le_sInf_iff]
    rintro _ ⟨w, hw_eq, rfl⟩
    obtain ⟨u, hu⟩ := ((finThreeDifferential R).homologyπ_eq_zero_iff
      finThreeDifferential_comp_self (w - z₀)).mp (by rw [map_sub, hw_eq, hclass_eq, sub_self])
    have hw0_eq : w.val.val 0 = 1 := by
      have h0 := congrArg (fun v ↦ v.val 0) hu
      simp only [finThreeDifferential_apply_val, Fin.isValue, zero_ne_one, ↓reduceIte,
        AddSubgroupClass.coe_sub, Pi.sub_apply, z₀, single_val, Pi.single_eq_same] at h0
      exact eq_of_sub_eq_zero h0.symm
    simpa using le_actionLevel_of_ne_zero (hw0_eq ▸ one_ne_zero : w.val.val 0 ≠ 0)
  have hlev_z₁ : actionLevel z₁.val = 1 := by
    have h0 : actionLevel (single (0 : Fin 3) (1 : R) : NovikovModule R finThreePotential) = 0 := by
      simp [actionLevel_single (0 : Fin 3) one_ne_zero]
    have h1 : actionLevel (single (1 : Fin 3) (1 : R) : NovikovModule R finThreePotential) = 1 := by
      simp [actionLevel_single (1 : Fin 3) one_ne_zero]
    change actionLevel (single 0 1 + single 1 1) = 1
    rw [actionLevel_add_eq_max_of_ne (by rw [h0, h1]; norm_num), h0, h1]
    exact max_eq_right zero_le_one
  exact ⟨z₁, hne0, le_antisymm hspec_le hspec_ge, hlev_z₁⟩

end SpectralWitness

end TauCeti.NovikovModule
