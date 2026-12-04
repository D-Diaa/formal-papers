module

public import PaperLib.Analysis.ScatteringDispersionEstimates.WaveOperator.Defs
public import TauCeti.Analysis.Semigroups.Group.Unitary

/-!
# Unitary Wave Domains, Chain Rule, and the Scattering Operator

For unitary strongly continuous groups $U, U_0$ on a complex Hilbert space $H$, the Møller wave
domains (`waveDomainAtTop`, `waveDomainAtBot`) are closed complex submodules
(`isClosed_waveDomainAtTop`, `hasWaveLimitAtTop_of_dense`), the wave limits preserve inner products
and norms, satisfy the chain rule (`HasWaveLimitAtTop.trans`,
`HasWaveLimitAtTop.waveLimitAtTop_trans`), and bundle into linear isometries (`waveIsometryAtTop`,
`waveIsometryAtBot`) assembling the scattering operator $S = \Omega_+^* \Omega_-$
(`scatteringOperator`). $S$ commutes unconditionally with $U_0$ (`scatteringOperator_apply_group`)
and is unitary under asymptotic completeness $\mathrm{ran}(\Omega_+) = \mathrm{ran}(\Omega_-)$
(`adjoint_comp_scatteringOperator`, `scatteringOperator_comp_adjoint`,
`bijective_scatteringOperator`).

## Main declarations

- `StronglyContinuousGroup.waveDomainAtTop`, `StronglyContinuousGroup.waveDomainAtBot`,
  `StronglyContinuousGroup.isClosed_waveDomainAtTop`,
  `StronglyContinuousGroup.hasWaveLimitAtTop_of_dense`
- `StronglyContinuousGroup.norm_group_sub_eq_norm_sub_waveComparison`,
  `StronglyContinuousGroup.HasWaveLimitAtTop.inner_waveLimitAtTop`,
  `StronglyContinuousGroup.HasWaveLimitAtTop.norm_waveLimitAtTop`,
  `StronglyContinuousGroup.HasWaveLimitAtTop.trans`,
  `StronglyContinuousGroup.HasWaveLimitAtTop.waveLimitAtTop_trans`
- `StronglyContinuousGroup.waveIsometryAtTop`, `StronglyContinuousGroup.waveIsometryAtBot`,
  `StronglyContinuousGroup.scatteringOperator`,
  `StronglyContinuousGroup.scatteringOperator_apply_group`,
  `StronglyContinuousGroup.adjoint_comp_scatteringOperator`,
  `StronglyContinuousGroup.scatteringOperator_comp_adjoint`,
  `StronglyContinuousGroup.bijective_scatteringOperator`
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace TauCeti.Semigroups.StronglyContinuousGroup

/-! ### Unitary wave domains, isometry, closedness, chain rule, and scattering operator -/

section UnitaryHilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section UnitaryPairOps

variable {U U₀ : StronglyContinuousGroup H}

/-- For unitary groups $U$ and $U_0$, the wave comparison operators are complex-linear. -/
theorem waveComparison_smul_complex (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (t : ℝ) (z : ℂ) (x : H) :
    waveComparison U U₀ t (z • x) = z • waveComparison U U₀ t x := by
  rw [waveComparison_apply, hU₀.map_smul, hU.map_smul, waveComparison_apply]

/-- For unitary groups $U$ and $U_0$, forward wave convergence is closed under complex scalar
multiplication. -/
theorem HasWaveLimitAtTop.smul_complex (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    {x : H} (hx : HasWaveLimitAtTop U U₀ x) (z : ℂ) : HasWaveLimitAtTop U U₀ (z • x) :=
  ⟨z • waveLimitAtTop U U₀ x, by
    simpa [waveComparison_smul_complex hU hU₀] using hx.tendsto.const_smul z⟩

/-- Complex homogeneity of the forward Møller wave limit for unitary groups. -/
theorem HasWaveLimitAtTop.waveLimitAtTop_smul_complex (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    {x : H} (hx : HasWaveLimitAtTop U U₀ x) (z : ℂ) :
    waveLimitAtTop U U₀ (z • x) = z • waveLimitAtTop U U₀ x :=
  HasWaveLimitAtTop.waveLimitAtTop_eq
    (by simpa [waveComparison_smul_complex hU hU₀] using hx.tendsto.const_smul z)

/-- For unitary groups $U$ and $U_0$, backward wave convergence is closed under complex scalar
multiplication. -/
theorem HasWaveLimitAtBot.smul_complex (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    {x : H} (hx : HasWaveLimitAtBot U U₀ x) (z : ℂ) : HasWaveLimitAtBot U U₀ (z • x) :=
  (hasWaveLimitAtBot_iff_reflect U U₀ _).mpr
    (((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).smul_complex hU.reflect hU₀.reflect z)

/-- Complex homogeneity of the backward Møller wave limit for unitary groups. -/
theorem HasWaveLimitAtBot.waveLimitAtBot_smul_complex (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    {x : H} (hx : HasWaveLimitAtBot U U₀ x) (z : ℂ) :
    waveLimitAtBot U U₀ (z • x) = z • waveLimitAtBot U U₀ x := by
  rw [waveLimitAtBot_eq_reflect, waveLimitAtBot_eq_reflect U U₀ x]
  exact ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).waveLimitAtTop_smul_complex
    hU.reflect hU₀.reflect z

/-- Inner-product preservation by wave comparison operators of unitary groups. -/
theorem inner_waveComparison (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) (t : ℝ) (x y : H) :
    ⟪waveComparison U U₀ t x, waveComparison U U₀ t y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [waveComparison_apply, waveComparison_apply, hU.inner_map_map, hU₀.inner_map_map]

/-- Norm preservation by wave comparison operators of unitary groups. -/
theorem norm_waveComparison (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) (t : ℝ) (x : H) :
    ‖waveComparison U U₀ t x‖ = ‖x‖ := by
  rw [waveComparison_apply, hU.norm_map, hU₀.norm_map]

/-- Inner-product preservation by the forward Møller wave limit of unitary groups. -/
theorem HasWaveLimitAtTop.inner_waveLimitAtTop (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    {x y : H} (hx : HasWaveLimitAtTop U U₀ x) (hy : HasWaveLimitAtTop U U₀ y) :
    ⟪waveLimitAtTop U U₀ x, waveLimitAtTop U U₀ y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hconst : Tendsto (fun t : ℝ ↦ ⟪waveComparison U U₀ t x, waveComparison U U₀ t y⟫_ℂ) atTop
      (𝓝 ⟪x, y⟫_ℂ) := by simpa only [inner_waveComparison hU hU₀] using tendsto_const_nhds
  exact tendsto_nhds_unique (hx.tendsto.inner hy.tendsto) hconst

/-- Norm preservation by the forward Møller wave limit of unitary groups. -/
theorem HasWaveLimitAtTop.norm_waveLimitAtTop (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    {x : H} (hx : HasWaveLimitAtTop U U₀ x) : ‖waveLimitAtTop U U₀ x‖ = ‖x‖ := by
  have hconst : Tendsto (fun t : ℝ ↦ ‖waveComparison U U₀ t x‖) atTop (𝓝 ‖x‖) := by
    simpa only [norm_waveComparison hU hU₀] using tendsto_const_nhds
  exact tendsto_nhds_unique hx.tendsto.norm hconst

/-- Inner-product preservation by the backward Møller wave limit of unitary groups. -/
theorem HasWaveLimitAtBot.inner_waveLimitAtBot (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    {x y : H} (hx : HasWaveLimitAtBot U U₀ x) (hy : HasWaveLimitAtBot U U₀ y) :
    ⟪waveLimitAtBot U U₀ x, waveLimitAtBot U U₀ y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [waveLimitAtBot_eq_reflect U U₀ x, waveLimitAtBot_eq_reflect U U₀ y]
  exact ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).inner_waveLimitAtTop hU.reflect hU₀.reflect
    ((hasWaveLimitAtBot_iff_reflect U U₀ y).mp hy)

/-- Norm preservation by the backward Møller wave limit of unitary groups. -/
theorem HasWaveLimitAtBot.norm_waveLimitAtBot (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    {x : H} (hx : HasWaveLimitAtBot U U₀ x) : ‖waveLimitAtBot U U₀ x‖ = ‖x‖ := by
  rw [waveLimitAtBot_eq_reflect]
  exact ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).norm_waveLimitAtTop hU.reflect hU₀.reflect

/-- Isometric norm identity $\lVert U(t) y - U_0(t) x \rVert = \lVert y - W(t) x \rVert$ for a
unitary group $U$, converting orbit tracking distances into wave comparison distances. -/
theorem norm_group_sub_eq_norm_sub_waveComparison
    (hU : U.IsUnitary) (t : ℝ) (x y : H) :
    ‖U t y - U₀ t x‖ = ‖y - waveComparison U U₀ t x‖ := by
  rw [← hU.norm_map (-t), map_sub, U.map_neg_apply_map_apply, waveComparison_apply]

/-- Forward asymptotic tracking: when $U$ is unitary and $x$ has a forward wave limit, the
interacting orbit $U(t) \Omega_+(U, U_0) x$ approaches the free orbit $U_0(t) x$ in norm as
$t \to +\infty$. -/
theorem HasWaveLimitAtTop.tendsto_norm_group_sub
    (hU : U.IsUnitary) {x : H} (hx : HasWaveLimitAtTop U U₀ x) :
    Tendsto (fun t ↦ ‖U t (waveLimitAtTop U U₀ x) - U₀ t x‖) atTop (𝓝 0) :=
  (tendsto_iff_norm_sub_tendsto_zero.mp hx.tendsto).congr fun t ↦ by
    rw [norm_group_sub_eq_norm_sub_waveComparison hU, norm_sub_rev]

/-- Backward asymptotic tracking: when $U$ is unitary and $x$ has a backward wave limit, the
interacting orbit $U(t) \Omega_-(U, U_0) x$ approaches the free orbit $U_0(t) x$ in norm as
$t \to -\infty$. -/
theorem HasWaveLimitAtBot.tendsto_norm_group_sub
    (hU : U.IsUnitary) {x : H} (hx : HasWaveLimitAtBot U U₀ x) :
    Tendsto (fun t ↦ ‖U t (waveLimitAtBot U U₀ x) - U₀ t x‖) atBot (𝓝 0) :=
  (tendsto_iff_norm_sub_tendsto_zero.mp hx.tendsto).congr fun t ↦ by
    rw [norm_group_sub_eq_norm_sub_waveComparison hU, norm_sub_rev]

end UnitaryPairOps

/-- The forward Møller wave convergence domain of two unitary groups on a complex inner product
space, bundled as a complex submodule. -/
def waveDomainAtTop (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) : Submodule ℂ H where
  carrier := {x | HasWaveLimitAtTop U U₀ x}
  zero_mem' := hasWaveLimitAtTop_zero U U₀
  add_mem' hx hy := hx.add hy
  smul_mem' z _ hx := hx.smul_complex hU hU₀ z

/-- Membership characterization of `waveDomainAtTop` in terms of `HasWaveLimitAtTop`. -/
@[simp, grind =]
theorem mem_waveDomainAtTop_iff (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) (x : H) :
    x ∈ waveDomainAtTop U U₀ hU hU₀ ↔ HasWaveLimitAtTop U U₀ x := Iff.rfl

/-- Underlying carrier set of `waveDomainAtTop`. -/
@[simp]
theorem coe_waveDomainAtTop (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) :
    (waveDomainAtTop U U₀ hU hU₀ : Set H) = {x | HasWaveLimitAtTop U U₀ x} := rfl

/-- The backward Møller wave convergence domain of two unitary groups on a complex inner product
space, bundled as a complex submodule. -/
def waveDomainAtBot (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) : Submodule ℂ H where
  carrier := {x | HasWaveLimitAtBot U U₀ x}
  zero_mem' := hasWaveLimitAtBot_zero U U₀
  add_mem' hx hy := hx.add hy
  smul_mem' z _ hx := hx.smul_complex hU hU₀ z

/-- Membership characterization of `waveDomainAtBot` in terms of `HasWaveLimitAtBot`. -/
@[simp, grind =]
theorem mem_waveDomainAtBot_iff (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) (x : H) :
    x ∈ waveDomainAtBot U U₀ hU hU₀ ↔ HasWaveLimitAtBot U U₀ x := Iff.rfl

/-- Underlying carrier set of `waveDomainAtBot`. -/
@[simp]
theorem coe_waveDomainAtBot (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) :
    (waveDomainAtBot U U₀ hU hU₀ : Set H) = {x | HasWaveLimitAtBot U U₀ x} := rfl

/-! ### Closedness and density extension -/

/-- On a complete complex Hilbert space, the forward Møller wave convergence domain of two unitary
groups is closed. -/
theorem isClosed_waveDomainAtTop [CompleteSpace H]
    (U U₀ : StronglyContinuousGroup H) (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) :
    IsClosed (waveDomainAtTop U U₀ hU hU₀ : Set H) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [SetLike.mem_coe, mem_waveDomainAtTop_iff]
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 3) (by positivity)
  rw [SetLike.mem_coe, mem_waveDomainAtTop_iff] at hz_mem
  obtain ⟨T, hT⟩ := Metric.cauchySeq_iff.mp hz_mem.tendsto.cauchySeq (ε / 3) (by positivity)
  refine ⟨T, fun t ht s hs ↦ ?_⟩
  have hdecomp : waveComparison U U₀ t x - waveComparison U U₀ s x =
      waveComparison U U₀ t (x - z) + (waveComparison U U₀ t z - waveComparison U U₀ s z) +
        waveComparison U U₀ s (z - x) := by simp only [map_sub]; abel
  rw [dist_eq_norm, hdecomp]
  have hxz : ‖x - z‖ < ε / 3 := by rwa [← dist_eq_norm]
  have hzx : ‖z - x‖ < ε / 3 := by rwa [norm_sub_rev]
  have hts : ‖waveComparison U U₀ t z - waveComparison U U₀ s z‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hT t ht s hs
  calc ‖waveComparison U U₀ t (x - z) + (waveComparison U U₀ t z - waveComparison U U₀ s z) +
          waveComparison U U₀ s (z - x)‖
      ≤ ‖waveComparison U U₀ t (x - z)‖ + ‖waveComparison U U₀ t z - waveComparison U U₀ s z‖ +
          ‖waveComparison U U₀ s (z - x)‖ := norm_add₃_le
    _ = ‖x - z‖ + ‖waveComparison U U₀ t z - waveComparison U U₀ s z‖ + ‖z - x‖ := by
        rw [norm_waveComparison hU hU₀, norm_waveComparison hU hU₀]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- If forward wave limits exist on a dense subset $S$ of a complete Hilbert space for unitary
groups $U$ and $U_0$, then forward wave limits exist on the entire Hilbert space. -/
theorem hasWaveLimitAtTop_of_dense [CompleteSpace H]
    {U U₀ : StronglyContinuousGroup H} (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    {S : Set H} (hS : Dense S) (hlim : ∀ x ∈ S, HasWaveLimitAtTop U U₀ x) (x : H) :
    HasWaveLimitAtTop U U₀ x :=
  (mem_waveDomainAtTop_iff U U₀ hU hU₀ x).mp <|
    closure_minimal (fun z hz ↦ (mem_waveDomainAtTop_iff U U₀ hU hU₀ z).mpr (hlim z hz))
      (isClosed_waveDomainAtTop U U₀ hU hU₀) (hS x)

/-- On a complete complex Hilbert space, the backward Møller wave convergence domain of two unitary
groups is closed. -/
theorem isClosed_waveDomainAtBot [CompleteSpace H]
    (U U₀ : StronglyContinuousGroup H) (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) :
    IsClosed (waveDomainAtBot U U₀ hU hU₀ : Set H) := by
  have heq : (waveDomainAtBot U U₀ hU hU₀ : Set H) =
      (waveDomainAtTop U.reflect U₀.reflect hU.reflect hU₀.reflect : Set H) :=
    Set.ext fun x ↦ hasWaveLimitAtBot_iff_reflect U U₀ x
  exact heq ▸ isClosed_waveDomainAtTop U.reflect U₀.reflect hU.reflect hU₀.reflect

/-- If backward wave limits exist on a dense subset $S$ of a complete Hilbert space for unitary
groups $U$ and $U_0$, then backward wave limits exist on the entire Hilbert space. -/
theorem hasWaveLimitAtBot_of_dense [CompleteSpace H]
    {U U₀ : StronglyContinuousGroup H} (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    {S : Set H} (hS : Dense S) (hlim : ∀ x ∈ S, HasWaveLimitAtBot U U₀ x) (x : H) :
    HasWaveLimitAtBot U U₀ x :=
  (hasWaveLimitAtBot_iff_reflect U U₀ x).mpr <|
    hasWaveLimitAtTop_of_dense hU.reflect hU₀.reflect hS
      (fun z hz ↦ (hasWaveLimitAtBot_iff_reflect U U₀ z).mp (hlim z hz)) x

/-! ### Chain rule for wave operators -/

private lemma tendsto_waveComparison_trans {U₂ U₁ U₀ : StronglyContinuousGroup H}
    (hU₂ : U₂.IsUnitary) (hU₁ : U₁.IsUnitary) {x : H}
    (hx₁ : HasWaveLimitAtTop U₁ U₀ x) (hx₂ : HasWaveLimitAtTop U₂ U₁ (waveLimitAtTop U₁ U₀ x)) :
    Tendsto (fun t ↦ waveComparison U₂ U₀ t x) atTop
      (𝓝 (waveLimitAtTop U₂ U₁ (waveLimitAtTop U₁ U₀ x))) := by
  have hdiff_norm : Tendsto (fun t ↦ ‖waveComparison U₂ U₀ t x -
      waveComparison U₂ U₁ t (waveLimitAtTop U₁ U₀ x)‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hx₁.tendsto).congr fun t ↦ by
      rw [← hU₁.norm_map t, ← hU₂.norm_map (-t), map_sub, map_sub, waveComparison_apply,
        U₁.map_apply_map_neg_apply, waveComparison_apply, waveComparison_apply]
  have hdiff : Tendsto (fun t ↦ waveComparison U₂ U₀ t x -
      waveComparison U₂ U₁ t (waveLimitAtTop U₁ U₀ x)) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hdiff_norm)
  simpa only [zero_add, sub_add_cancel] using hdiff.add hx₂.tendsto

/-- **Chain rule for forward wave convergence**: for unitary groups $U_2$ and $U_1$, if
$x$ lies in the forward wave domain of $(U_1, U_0)$ and $\Omega_+(U_1, U_0) x$ lies in the forward
wave domain of $(U_2, U_1)$, then $x$ lies in the forward wave domain of $(U_2, U_0)$. -/
theorem HasWaveLimitAtTop.trans {U₂ U₁ U₀ : StronglyContinuousGroup H}
    (hU₂ : U₂.IsUnitary) (hU₁ : U₁.IsUnitary) {x : H}
    (hx₁ : HasWaveLimitAtTop U₁ U₀ x) (hx₂ : HasWaveLimitAtTop U₂ U₁ (waveLimitAtTop U₁ U₀ x)) :
    HasWaveLimitAtTop U₂ U₀ x :=
  ⟨waveLimitAtTop U₂ U₁ (waveLimitAtTop U₁ U₀ x), tendsto_waveComparison_trans hU₂ hU₁ hx₁ hx₂⟩

/-- **Chain rule for forward wave operators**: for unitary groups $U_2$ and $U_1$,
$\Omega_+(U_2, U_0) x = \Omega_+(U_2, U_1)(\Omega_+(U_1, U_0) x)$. -/
theorem HasWaveLimitAtTop.waveLimitAtTop_trans {U₂ U₁ U₀ : StronglyContinuousGroup H}
    (hU₂ : U₂.IsUnitary) (hU₁ : U₁.IsUnitary) {x : H}
    (hx₁ : HasWaveLimitAtTop U₁ U₀ x) (hx₂ : HasWaveLimitAtTop U₂ U₁ (waveLimitAtTop U₁ U₀ x)) :
    waveLimitAtTop U₂ U₀ x = waveLimitAtTop U₂ U₁ (waveLimitAtTop U₁ U₀ x) :=
  HasWaveLimitAtTop.waveLimitAtTop_eq (tendsto_waveComparison_trans hU₂ hU₁ hx₁ hx₂)

/-- **Chain rule for backward wave convergence**: for unitary groups $U_2$ and $U_1$, if
$x$ lies in the backward wave domain of $(U_1, U_0)$ and $\Omega_-(U_1, U_0) x$ lies in the
backward wave domain of $(U_2, U_1)$, then $x$ lies in the backward wave domain of $(U_2, U_0)$. -/
theorem HasWaveLimitAtBot.trans {U₂ U₁ U₀ : StronglyContinuousGroup H}
    (hU₂ : U₂.IsUnitary) (hU₁ : U₁.IsUnitary) {x : H}
    (hx₁ : HasWaveLimitAtBot U₁ U₀ x) (hx₂ : HasWaveLimitAtBot U₂ U₁ (waveLimitAtBot U₁ U₀ x)) :
    HasWaveLimitAtBot U₂ U₀ x := by
  rw [hasWaveLimitAtBot_iff_reflect]
  have hx₂' : HasWaveLimitAtTop U₂.reflect U₁.reflect (waveLimitAtTop U₁.reflect U₀.reflect x) := by
    rw [← waveLimitAtBot_eq_reflect]; exact (hasWaveLimitAtBot_iff_reflect U₂ U₁ _).mp hx₂
  exact ((hasWaveLimitAtBot_iff_reflect U₁ U₀ x).mp hx₁).trans hU₂.reflect hU₁.reflect hx₂'

/-- **Chain rule for backward wave operators**: for unitary groups $U_2$ and $U_1$,
$\Omega_-(U_2, U_0) x = \Omega_-(U_2, U_1)(\Omega_-(U_1, U_0) x)$. -/
theorem HasWaveLimitAtBot.waveLimitAtBot_trans {U₂ U₁ U₀ : StronglyContinuousGroup H}
    (hU₂ : U₂.IsUnitary) (hU₁ : U₁.IsUnitary) {x : H}
    (hx₁ : HasWaveLimitAtBot U₁ U₀ x) (hx₂ : HasWaveLimitAtBot U₂ U₁ (waveLimitAtBot U₁ U₀ x)) :
    waveLimitAtBot U₂ U₀ x = waveLimitAtBot U₂ U₁ (waveLimitAtBot U₁ U₀ x) := by
  rw [waveLimitAtBot_eq_reflect, waveLimitAtBot_eq_reflect U₂ U₁,
    waveLimitAtBot_eq_reflect U₁ U₀ x]
  have hx₂' : HasWaveLimitAtTop U₂.reflect U₁.reflect (waveLimitAtTop U₁.reflect U₀.reflect x) := by
    rw [← waveLimitAtBot_eq_reflect]; exact (hasWaveLimitAtBot_iff_reflect U₂ U₁ _).mp hx₂
  exact ((hasWaveLimitAtBot_iff_reflect U₁ U₀ x).mp hx₁).waveLimitAtTop_trans
    hU₂.reflect hU₁.reflect hx₂'

/-! ### Bundled wave linear isometries and the scattering operator -/

/-- When forward wave limits exist everywhere on $H$, $\Omega_+(U, U_0)$ bundles into a complex
linear isometry $H \to_{\mathrm{li}} H$. -/
noncomputable def waveIsometryAtTop (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) :
    H →ₗᵢ[ℂ] H where
  toLinearMap :=
    { toFun := waveLimitAtTop U U₀
      map_add' x y := (hPlus x).waveLimitAtTop_add (hPlus y)
      map_smul' z x := (hPlus x).waveLimitAtTop_smul_complex hU hU₀ z }
  norm_map' x := (hPlus x).norm_waveLimitAtTop hU hU₀

/-- Pointwise evaluation of the bundled forward wave isometry `waveIsometryAtTop`. -/
@[simp, grind =]
theorem waveIsometryAtTop_apply (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (x : H) :
    waveIsometryAtTop U U₀ hU hU₀ hPlus x = waveLimitAtTop U U₀ x := rfl

/-- When backward wave limits exist everywhere on $H$, $\Omega_-(U, U_0)$ bundles into a complex
linear isometry $H \to_{\mathrm{li}} H$. -/
noncomputable def waveIsometryAtBot (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x) :
    H →ₗᵢ[ℂ] H where
  toLinearMap :=
    { toFun := waveLimitAtBot U U₀
      map_add' x y := (hMinus x).waveLimitAtBot_add (hMinus y)
      map_smul' z x := (hMinus x).waveLimitAtBot_smul_complex hU hU₀ z }
  norm_map' x := (hMinus x).norm_waveLimitAtBot hU hU₀

/-- Pointwise evaluation of the bundled backward wave isometry `waveIsometryAtBot`. -/
@[simp, grind =]
theorem waveIsometryAtBot_apply (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x) (x : H) :
    waveIsometryAtBot U U₀ hU hU₀ hMinus x = waveLimitAtBot U U₀ x := rfl

section ScatteringOperator

variable [CompleteSpace H]

/-- The **scattering operator** $S = \Omega_+^* \Omega_- : H \to_L H$ associated with globally
defined Møller wave isometries of unitary groups $U$ and $U_0$ on a complete complex Hilbert
space. -/
noncomputable def scatteringOperator (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x) :
    H →L[ℂ] H :=
  (ContinuousLinearMap.adjoint
    (waveIsometryAtTop U U₀ hU hU₀ hPlus).toContinuousLinearMap).comp
    (waveIsometryAtBot U U₀ hU hU₀ hMinus).toContinuousLinearMap

/-- Definitional unfolding of `scatteringOperator` as $\Omega_+^* \circ \Omega_-$. -/
theorem scatteringOperator_def (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x) :
    scatteringOperator U U₀ hU hU₀ hPlus hMinus =
      (ContinuousLinearMap.adjoint
        (waveIsometryAtTop U U₀ hU hU₀ hPlus).toContinuousLinearMap).comp
        (waveIsometryAtBot U U₀ hU hU₀ hMinus).toContinuousLinearMap := rfl

/-- Pointwise evaluation of `scatteringOperator` on a vector $x \in H$. -/
theorem scatteringOperator_apply (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x) (x : H) :
    scatteringOperator U U₀ hU hU₀ hPlus hMinus x =
      ContinuousLinearMap.adjoint
        (waveIsometryAtTop U U₀ hU hU₀ hPlus).toContinuousLinearMap (waveLimitAtBot U U₀ x) := rfl

/-- Inner-product characterization $\langle S x, y \rangle = \langle \Omega_- x, \Omega_+ y \rangle$
of the scattering operator. -/
@[simp]
theorem inner_scatteringOperator (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x) (x y : H) :
    ⟪scatteringOperator U U₀ hU hU₀ hPlus hMinus x, y⟫_ℂ =
      ⟪waveLimitAtBot U U₀ x, waveLimitAtTop U U₀ y⟫_ℂ := by
  rw [scatteringOperator_apply, ContinuousLinearMap.adjoint_inner_left]; rfl

/-- **Free-evolution commutation**: the scattering operator commutes unconditionally with every
operator $U_0(t)$ of the free unitary group, without assuming asymptotic completeness. -/
theorem scatteringOperator_apply_group (U U₀ : StronglyContinuousGroup H)
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x)
    (t : ℝ) (x : H) :
    scatteringOperator U U₀ hU hU₀ hPlus hMinus (U₀ t x) =
      U₀ t (scatteringOperator U U₀ hU hU₀ hPlus hMinus x) := by
  apply ext_inner_right ℂ
  intro y
  calc ⟪scatteringOperator U U₀ hU hU₀ hPlus hMinus (U₀ t x), y⟫_ℂ
      = ⟪U t (waveLimitAtBot U U₀ x), waveLimitAtTop U U₀ y⟫_ℂ := by
        rw [inner_scatteringOperator, (hMinus x).waveLimitAtBot_apply_group t]
    _ = ⟪waveLimitAtBot U U₀ x, waveLimitAtTop U U₀ (U₀ (-t) y)⟫_ℂ := by
        rw [← hU.inner_map_map (-t), U.map_neg_apply_map_apply,
          ← (hPlus y).waveLimitAtTop_apply_group (-t)]
    _ = ⟪U₀ t (scatteringOperator U U₀ hU hU₀ hPlus hMinus x), y⟫_ℂ := by
        rw [← inner_scatteringOperator U U₀ hU hU₀ hPlus hMinus x (U₀ (-t) y),
          ← hU₀.inner_map_map t, U₀.map_apply_map_neg_apply]

private lemma linearIsometry_adjoint_comp_apply {L₁ L₂ : H →ₗᵢ[ℂ] H}
    (hrange : Set.range L₂ ⊆ Set.range L₁) (x : H) :
    L₁ (((ContinuousLinearMap.adjoint L₁.toContinuousLinearMap).comp L₂.toContinuousLinearMap) x) =
      L₂ x := by
  obtain ⟨z, hz⟩ := hrange ⟨x, rfl⟩
  have hadj : ContinuousLinearMap.adjoint L₁.toContinuousLinearMap (L₁ z) = z :=
    ext_inner_right ℂ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]; exact L₁.inner_map_map z y
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, ← hz, hadj, hz]

private lemma adjoint_comp_self_of_range_subset {L₁ L₂ : H →ₗᵢ[ℂ] H}
    (hrange : Set.range L₂ ⊆ Set.range L₁) :
    (ContinuousLinearMap.adjoint
        ((ContinuousLinearMap.adjoint L₁.toContinuousLinearMap).comp
          L₂.toContinuousLinearMap)).comp
      ((ContinuousLinearMap.adjoint L₁.toContinuousLinearMap).comp L₂.toContinuousLinearMap) =
      ContinuousLinearMap.id ℂ H := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.id_apply, ← L₁.inner_map_map,
    linearIsometry_adjoint_comp_apply hrange x, linearIsometry_adjoint_comp_apply hrange y,
    L₂.inner_map_map]

/-- Whenever $\mathrm{ran}(\Omega_-) \subseteq \mathrm{ran}(\Omega_+)$, the forward wave isometry
intertwines the scattering operator with the backward wave isometry: $\Omega_+ S x = \Omega_- x$. -/
theorem waveIsometryAtTop_scatteringOperator_apply {U U₀ : StronglyContinuousGroup H}
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x)
    (hrange : Set.range (waveIsometryAtBot U U₀ hU hU₀ hMinus) ⊆
      Set.range (waveIsometryAtTop U U₀ hU hU₀ hPlus)) (x : H) :
    waveIsometryAtTop U U₀ hU hU₀ hPlus (scatteringOperator U U₀ hU hU₀ hPlus hMinus x) =
      waveIsometryAtBot U U₀ hU hU₀ hMinus x :=
  linearIsometry_adjoint_comp_apply hrange x

/-- Whenever $\mathrm{ran}(\Omega_-) \subseteq \mathrm{ran}(\Omega_+)$, the scattering operator is
norm-preserving on all of $H$. -/
theorem norm_scatteringOperator {U U₀ : StronglyContinuousGroup H}
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x)
    (hrange : Set.range (waveIsometryAtBot U U₀ hU hU₀ hMinus) ⊆
      Set.range (waveIsometryAtTop U U₀ hU hU₀ hPlus)) (x : H) :
    ‖scatteringOperator U U₀ hU hU₀ hPlus hMinus x‖ = ‖x‖ := by
  rw [← (waveIsometryAtTop U U₀ hU hU₀ hPlus).norm_map,
    waveIsometryAtTop_scatteringOperator_apply hU hU₀ hPlus hMinus hrange x,
    (waveIsometryAtBot U U₀ hU hU₀ hMinus).norm_map]

/-- Under asymptotic completeness $\mathrm{ran}(\Omega_+) = \mathrm{ran}(\Omega_-)$, the scattering
operator satisfies $S^* S = \mathrm{id}_H$. -/
theorem adjoint_comp_scatteringOperator {U U₀ : StronglyContinuousGroup H}
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x)
    (hcomplete : Set.range (waveIsometryAtTop U U₀ hU hU₀ hPlus) =
      Set.range (waveIsometryAtBot U U₀ hU hU₀ hMinus)) :
    (ContinuousLinearMap.adjoint (scatteringOperator U U₀ hU hU₀ hPlus hMinus)).comp
        (scatteringOperator U U₀ hU hU₀ hPlus hMinus) =
      ContinuousLinearMap.id ℂ H :=
  adjoint_comp_self_of_range_subset hcomplete.symm.subset

/-- Under asymptotic completeness $\mathrm{ran}(\Omega_+) = \mathrm{ran}(\Omega_-)$, the scattering
operator satisfies $S S^* = \mathrm{id}_H$. -/
theorem scatteringOperator_comp_adjoint {U U₀ : StronglyContinuousGroup H}
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x)
    (hcomplete : Set.range (waveIsometryAtTop U U₀ hU hU₀ hPlus) =
      Set.range (waveIsometryAtBot U U₀ hU hU₀ hMinus)) :
    (scatteringOperator U U₀ hU hU₀ hPlus hMinus).comp
        (ContinuousLinearMap.adjoint (scatteringOperator U U₀ hU hU₀ hPlus hMinus)) =
      ContinuousLinearMap.id ℂ H := by
  simpa only [scatteringOperator_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] using adjoint_comp_self_of_range_subset hcomplete.subset

/-- Under asymptotic completeness $\mathrm{ran}(\Omega_+) = \mathrm{ran}(\Omega_-)$, the scattering
operator is bijective (hence unitary) on $H$. -/
theorem bijective_scatteringOperator {U U₀ : StronglyContinuousGroup H}
    (hU : U.IsUnitary) (hU₀ : U₀.IsUnitary)
    (hPlus : ∀ x, HasWaveLimitAtTop U U₀ x) (hMinus : ∀ x, HasWaveLimitAtBot U U₀ x)
    (hcomplete : Set.range (waveIsometryAtTop U U₀ hU hU₀ hPlus) =
      Set.range (waveIsometryAtBot U U₀ hU hU₀ hMinus)) :
    Function.Bijective (scatteringOperator U U₀ hU hU₀ hPlus hMinus) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨ContinuousLinearMap.adjoint
      (scatteringOperator U U₀ hU hU₀ hPlus hMinus) y,
      DFunLike.congr_fun (scatteringOperator_comp_adjoint hU hU₀ hPlus hMinus hcomplete) y⟩⟩
  have hleft := DFunLike.congr_fun (adjoint_comp_scatteringOperator hU hU₀ hPlus hMinus hcomplete)
  calc x = ((ContinuousLinearMap.adjoint (scatteringOperator U U₀ hU hU₀ hPlus hMinus)).comp
            (scatteringOperator U U₀ hU hU₀ hPlus hMinus)) x := (hleft x).symm
    _ = ((ContinuousLinearMap.adjoint (scatteringOperator U U₀ hU hU₀ hPlus hMinus)).comp
            (scatteringOperator U U₀ hU hU₀ hPlus hMinus)) y := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hxy]
    _ = y := hleft y

end ScatteringOperator

end UnitaryHilbertSpace

end TauCeti.Semigroups.StronglyContinuousGroup

end
