module

public import PaperLib.Analysis.Normed.Lp.ComplementedSubspace
public import PaperLib.Analysis.NormedSpace.PrimaryLp

import PaperLib.Analysis.Normed.Lp.HaarDiagonalExtraction
import PaperLib.Analysis.Normed.Lp.PelczynskiDecomposition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Alspach--Enflo--Odell Primarity of $L^p[0, 1]$ and Direct-Sum Rigidity

This module proves the Alspach--Enflo--Odell theorem on primarity of $L^p([0, 1]; \mathbb{K})$
for $1 < p < \infty$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, together with its
direct-sum rigidity corollary (`NormedSpace.equiv_lpUnitInterval_of_isTopCompl_of_equiv`,
combined with `NormedSpace.closedComplemented_equiv_lpUnitInterval_iff`) and base-case and
sharpness theorems:

1. **Alspach--Enflo--Odell primarity and real-exponent corollary**:
   `NormedSpace.alspachEnfloOdell_isPrimary_lpUnitInterval` (Alspach--Enflo--Odell, *Studia Math.*
   **60** (1977), 79--90, proved via the Enflo--Maurey block-Haar diagonal extraction and
   Pełczyński decomposition method) and `NormedSpace.isPrimary_lpUnitInterval_ofReal`.
2. **Direct-sum rigidity for distinct exponents in $(1, 2) \cup (2, \infty)$**:
   `NormedSpace.equiv_lpUnitInterval_of_isTopCompl_of_equiv` combines Alspach--Enflo--Odell
   primarity with the Albiac--Kalton complemented-subspace classification
   (`NormedSpace.closedComplemented_equiv_lpUnitInterval_iff` in
   `PaperLib.Analysis.Normed.Lp.ComplementedSubspace`).
3. **Base case and sharpness witnesses**:
   - `NormedSpace.isPrimary_lpUnitInterval_two`: $L^2([0, 1]; \mathbb{K})$ is primary via the
     Hilbert isomorphism `MeasureTheory.nonempty_lpUnitInterval_two_equiv_lp_two`.
   - `NormedSpace.not_isPrimary_of_two_le_finrank` and `NormedSpace.not_isPrimary_Lp_count_fin_two`:
     any finite-dimensional normed space of dimension at least $2$ over a complete nontrivially
     normed field---in particular the $2$-atom discrete space $L^p(\{0, 1\}, \mathrm{count};
     \mathbb{K})$ for every $1 \le p \le \infty$---fails to be primary.
   - `NormedSpace.exists_isTopCompl_lpUnitInterval_not_equiv_of_eq` and
     `NormedSpace.exists_isTopCompl_lpUnitInterval_not_equiv_of_eq_two`: sharpness of the exponent
     restrictions $p \neq q$ and $q \neq 2$ in
     `NormedSpace.equiv_lpUnitInterval_of_isTopCompl_of_equiv`.

## Main declarations

- `NormedSpace.alspachEnfloOdell_isPrimary_lpUnitInterval`
- `NormedSpace.isPrimary_lpUnitInterval_ofReal`
- `NormedSpace.equiv_lpUnitInterval_of_isTopCompl_of_equiv`
- `NormedSpace.isPrimary_lpUnitInterval_two`
- `NormedSpace.not_isPrimary_of_two_le_finrank`, `NormedSpace.not_isPrimary_Lp_count_fin_two`
- `NormedSpace.exists_isTopCompl_lpUnitInterval_not_equiv_of_eq`,
  `NormedSpace.exists_isTopCompl_lpUnitInterval_not_equiv_of_eq_two`
-/

public section

noncomputable section

open MeasureTheory Module PaperLib Submodule
open scoped ENNReal

universe u

namespace NormedSpace

/-! ### 1. Alspach--Enflo--Odell Primarity and Direct-Sum Rigidity -/

section AlspachEnfloOdell

private theorem isPrimary_lp_unitInterval (𝕜 : Type u) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsPrimary 𝕜 (MeasureTheory.Lp 𝕜 p (volume : Measure unitInterval)) := by
  rw [isPrimary_iff]
  intro U V _ _ hUV
  let E := MeasureTheory.Lp 𝕜 p (volume : Measure unitInterval)
  let eUV : E ≃L[𝕜] U × V := (Submodule.prodEquivOfIsTopCompl U V hUV).symm
  let P_U : E →L[𝕜] U := (ContinuousLinearMap.fst 𝕜 U V).comp eUV.toContinuousLinearMap
  let P : E →L[𝕜] E := U.subtypeL.comp P_U
  let Q_V : E →L[𝕜] V := (ContinuousLinearMap.snd 𝕜 U V).comp eUV.toContinuousLinearMap
  have hQ_eq : ContinuousLinearMap.id 𝕜 E - P = V.subtypeL.comp Q_V := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hsplit : (eUV x).1.1 + (eUV x).2.1 = x :=
      (Submodule.prodEquivOfIsTopCompl U V hUV).apply_symm_apply x
    change x - (eUV x).1.1 = (eUV x).2.1
    exact sub_eq_of_eq_add' hsplit.symm
  let K : ℝ := max (1 : ℝ)
    ((TauCeti.unitInterval.haarUnconditionalBasis 𝕜 p hp hp_top).nnNormProjBound : ℝ)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℝ := (64 * K)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  let ε : ℕ → ℕ → ℝ := fun m n ↦ (c / 4) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ n)
  have hε_pos : ∀ m n, 0 < ε m n := fun m n ↦ by positivity
  have hε_nonneg : ∀ m n, 0 ≤ ε m n := fun m n ↦ (hε_pos m n).le
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum_half : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hε_sum : Summable (fun q : ℕ × ℕ ↦ ε q.1 q.2) :=
    (hgeom.mul_of_nonneg hgeom (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (c / 4)
  have hε_le : ∑' q : ℕ × ℕ, ε q.1 q.2 ≤ c := by
    have hgeom_norm : Summable (fun n : ℕ ↦ ‖(1 / 2 : ℝ) ^ n‖) :=
      hgeom.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
    rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hgeom_norm hgeom_norm, htsum_half]
    linarith
  rcases MeasureTheory.unitInterval.exists_blockHaarTree_of_projection hp hp_top P ε hε_pos with
    ⟨T, hdiag, hoff⟩ | ⟨T, hdiag, hoff⟩
  · left
    obtain ⟨R, hR⟩ := T.exists_retract_comp_of_matrix_bounds hp hp_top P ε hdiag hoff
      hε_nonneg hε_sum hε_le
    let H₀ := ((TauCeti.unitInterval.haarBasis 𝕜 p hp_top).coord 0).ker
    let J : H₀ →L[𝕜] U := P_U.comp ((T.embed 𝕜 p hp_top).toContinuousLinearMap.comp H₀.subtypeL)
    refine MeasureTheory.unitInterval.equiv_lp_of_isTopCompl_of_retract_haarHyperplane hp_top hUV
      J (R.comp U.subtypeL) ?_
    simpa only [J, P, ContinuousLinearMap.comp_assoc] using hR
  · right
    obtain ⟨R, hR⟩ := T.exists_retract_comp_of_matrix_bounds hp hp_top
      (ContinuousLinearMap.id 𝕜 E - P) ε hdiag hoff hε_nonneg hε_sum hε_le
    let H₀ := ((TauCeti.unitInterval.haarBasis 𝕜 p hp_top).coord 0).ker
    let J : H₀ →L[𝕜] V := Q_V.comp ((T.embed 𝕜 p hp_top).toContinuousLinearMap.comp H₀.subtypeL)
    refine MeasureTheory.unitInterval.equiv_lp_of_isTopCompl_of_retract_haarHyperplane hp_top
      hUV.symm J (R.comp V.subtypeL) ?_
    rw [hQ_eq] at hR
    simpa only [J, ContinuousLinearMap.comp_assoc] using hR

/-- **Alspach--Enflo--Odell primarity theorem** for $L^p[0, 1]$: for every finite exponent
$1 < p < \infty$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the Banach space
$L^p([0, 1]; \mathbb{K})$ is primary: in every topological direct-sum decomposition
$L^p[0, 1] = U \oplus_{\mathrm{top}} V$ into closed subspaces, at least one summand is
topologically linearly isomorphic to $L^p[0, 1]$.

Published source: D. Alspach, P. Enflo, and E. Odell, "On the structure of separable
$\mathcal{L}_p$ spaces $(1 < p < \infty)$", *Studia Math.* **60** (1977), 79--90. -/
theorem alspachEnfloOdell_isPrimary_lpUnitInterval (𝕜 : Type u) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsPrimary 𝕜 (MeasureTheory.lpUnitInterval 𝕜 p) :=
  (isPrimary_congr (MeasureTheory.lpUnitIntervalEquivUnitInterval 𝕜 p).toContinuousLinearEquiv).2
    (isPrimary_lp_unitInterval 𝕜 hp hp_top)

/-- Real-exponent specialization of `NormedSpace.alspachEnfloOdell_isPrimary_lpUnitInterval`:
for every real $p > 1$, $L^p([0, 1]; \mathbb{K})$ is primary. -/
theorem isPrimary_lpUnitInterval_ofReal (𝕜 : Type u) [RCLike 𝕜]
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    IsPrimary 𝕜 (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)) :=
  alspachEnfloOdell_isPrimary_lpUnitInterval 𝕜
    (by simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).2 hp)
    ENNReal.ofReal_ne_top

private theorem closedComplemented_map_equiv {𝕜' E F G : Type*} [NontriviallyNormedField 𝕜']
    [NormedAddCommGroup E] [NormedSpace 𝕜' E]
    [NormedAddCommGroup F] [NormedSpace 𝕜' F]
    [NormedAddCommGroup G] [NormedSpace 𝕜' G]
    (e : E ≃L[𝕜'] F) {W : Submodule 𝕜' F} (hW : W.ClosedComplemented)
    (hWG : Nonempty (W ≃L[𝕜'] G)) :
    ∃ U : Submodule 𝕜' E, U.ClosedComplemented ∧ Nonempty (U ≃L[𝕜'] G) := by
  rcases hW with ⟨P, hP⟩
  rcases hWG with ⟨f⟩
  let U := W.comap e.toLinearMap
  let Q : E →L[𝕜'] U :=
    (e.ofSubmodule' W).symm.toContinuousLinearMap.comp (P.comp e.toContinuousLinearMap)
  refine ⟨U, ⟨Q, fun x ↦ ?_⟩, ⟨(e.ofSubmodule' W).trans f⟩⟩
  apply Subtype.ext
  change e.symm (P (e (x : E)) : F) = (x : E)
  have hxW : e (x : E) ∈ W := x.2
  have hPx : (P (e (x : E)) : F) = e (x : E) := congrArg Subtype.val (hP ⟨e (x : E), hxW⟩)
  rw [hPx, e.symm_apply_apply]

private def lpUnitIntervalCongrExp {𝕜' : Type*} [RCLike 𝕜'] {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ = p₂) :
    MeasureTheory.lpUnitInterval 𝕜' p₁ ≃ₗᵢ[𝕜'] MeasureTheory.lpUnitInterval 𝕜' p₂ where
  toFun f := ⟨f.1, by cases hp; exact f.2⟩
  invFun g := ⟨g.1, by cases hp; exact g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by cases hp; rfl

/-- **Direct-sum rigidity for $L^p[0, 1]$**: for distinct exponents $p, q \in (1, 2) \cup
(2, \infty)$, if $L^p[0, 1] = X_1 \oplus_{\mathrm{top}} X_2$ and $L^q[0, 1] = Y_1
\oplus_{\mathrm{top}} Y_2$ are topological direct sums of closed subspaces with $X_2 \cong Y_2$,
then $X_1 \cong L^p[0, 1]$, $Y_1 \cong L^q[0, 1]$, and both $X_1$ and $Y_1$ contain topologically
complemented subspaces isomorphic to $L^2[0, 1]$. -/
theorem equiv_lpUnitInterval_of_isTopCompl_of_equiv {𝕜 : Type u} [RCLike 𝕜]
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {X₁ X₂ : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))}
    {Y₁ Y₂ : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal q))}
    (hX₁ : IsClosed (X₁ : Set (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))))
    (hX₂ : IsClosed (X₂ : Set (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))))
    (hX12 : X₁.IsTopCompl X₂)
    (hY₁ : IsClosed (Y₁ : Set (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal q))))
    (hY₂ : IsClosed (Y₂ : Set (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal q))))
    (hY12 : Y₁.IsTopCompl Y₂)
    (heXY : Nonempty (X₂ ≃L[𝕜] Y₂)) :
    Nonempty (X₁ ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)) ∧
      Nonempty (Y₁ ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal q)) ∧
      (∃ U : Submodule 𝕜 X₁, U.ClosedComplemented ∧
        Nonempty (U ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 2)) ∧
      (∃ V : Submodule 𝕜 Y₁, V.ClosedComplemented ∧
        Nonempty (V ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 2)) := by
  rcases heXY with ⟨eXY⟩
  have hX₁_iso : Nonempty (X₁ ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)) := by
    have hPrim := (isPrimary_iff).1 (isPrimary_lpUnitInterval_ofReal 𝕜 hp)
    rcases hPrim X₁ X₂ hX₁ hX₂ hX12 with h1 | ⟨⟨eX2⟩⟩
    · exact h1
    · exfalso
      have hex : ∃ W : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal q)),
          W.ClosedComplemented ∧
            Nonempty (W ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)) :=
        ⟨Y₂, hY12.symm.closedComplemented, ⟨eXY.symm.trans eX2⟩⟩
      rcases (closedComplemented_equiv_lpUnitInterval_iff 𝕜 hq hp).1 hex with hpq_eq | hp2_eq
      · exact hpq hpq_eq
      · exact hp2 hp2_eq
  have hY₁_iso : Nonempty (Y₁ ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal q)) := by
    have hPrim := (isPrimary_iff).1 (isPrimary_lpUnitInterval_ofReal 𝕜 hq)
    rcases hPrim Y₁ Y₂ hY₁ hY₂ hY12 with h1 | ⟨⟨eY2⟩⟩
    · exact h1
    · exfalso
      have hex : ∃ W : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)),
          W.ClosedComplemented ∧
            Nonempty (W ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal q)) :=
        ⟨X₂, hX12.symm.closedComplemented, ⟨eXY.trans eY2⟩⟩
      rcases (closedComplemented_equiv_lpUnitInterval_iff 𝕜 hp hq).1 hex with hqp_eq | hq2_eq
      · exact hpq hqp_eq.symm
      · exact hq2 hq2_eq
  have hofReal2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hinst2 : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by rw [hofReal2]; norm_num⟩
  let eL2 : MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal (2 : ℝ)) ≃L[𝕜]
      MeasureTheory.lpUnitInterval 𝕜 2 :=
    (lpUnitIntervalCongrExp hofReal2).toContinuousLinearEquiv
  obtain ⟨eX1⟩ := hX₁_iso
  obtain ⟨eY1⟩ := hY₁_iso
  have hLp_L2 : ∃ W : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)),
      W.ClosedComplemented ∧ Nonempty (W ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 2) := by
    rcases (closedComplemented_equiv_lpUnitInterval_iff 𝕜 hp one_lt_two).2 (Or.inr rfl) with
      ⟨Wp, hWp, ⟨f⟩⟩
    exact ⟨Wp, hWp, ⟨f.trans eL2⟩⟩
  have hLq_L2 : ∃ W : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal q)),
      W.ClosedComplemented ∧ Nonempty (W ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 2) := by
    rcases (closedComplemented_equiv_lpUnitInterval_iff 𝕜 hq one_lt_two).2 (Or.inr rfl) with
      ⟨Wq, hWq, ⟨f⟩⟩
    exact ⟨Wq, hWq, ⟨f.trans eL2⟩⟩
  rcases hLp_L2 with ⟨Wp, hWp, hWp2⟩
  rcases hLq_L2 with ⟨Wq, hWq, hWq2⟩
  exact ⟨⟨eX1⟩, ⟨eY1⟩, closedComplemented_map_equiv eX1 hWp hWp2,
    closedComplemented_map_equiv eY1 hWq hWq2⟩

end AlspachEnfloOdell

/-! ### 2. Base Case ($p = 2$) and Sharpness Counterexamples -/

section BaseCaseAndSharpness

/-- The Hilbert space base case $p = 2$: $L^2([0, 1]; \mathbb{K})$ is primary. -/
theorem isPrimary_lpUnitInterval_two (𝕜 : Type u) [RCLike 𝕜] :
    IsPrimary 𝕜 (MeasureTheory.lpUnitInterval 𝕜 2) := by
  obtain ⟨e⟩ := MeasureTheory.nonempty_lpUnitInterval_two_equiv_lp_two 𝕜
  exact (isPrimary_congr e).2 (isPrimary_lp_two (𝕜 := 𝕜))

/-- Any finite-dimensional normed space `X` of dimension `≥ 2` over a complete nontrivially normed
field `𝕜` is **not** primary: splitting off a `1`-dimensional subspace leaves a complementary closed
subspace of dimension `finrank 𝕜 X - 1`, and neither has dimension equal to `finrank 𝕜 X`. -/
theorem not_isPrimary_of_two_le_finrank {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    (hdim : 2 ≤ Module.finrank 𝕜 X) : ¬ IsPrimary 𝕜 X := by
  intro hPrim
  rw [isPrimary_iff] at hPrim
  have hpos : 0 < Module.finrank 𝕜 X := lt_of_lt_of_le (by norm_num) hdim
  let b := Module.finBasisOfFinrankEq 𝕜 X (rfl : Module.finrank 𝕜 X = Module.finrank 𝕜 X)
  let i₀ : Fin (Module.finrank 𝕜 X) := ⟨0, hpos⟩
  let U : Submodule 𝕜 X := Submodule.span 𝕜 {b i₀}
  obtain ⟨V, hUV⟩ := U.exists_isCompl
  have hUfin : Module.finrank 𝕜 U = 1 := finrank_span_singleton (b.ne_zero i₀)
  have hsum : Module.finrank 𝕜 U + Module.finrank 𝕜 V = Module.finrank 𝕜 X := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq U V, hUV.codisjoint.eq_top,
      hUV.disjoint.eq_bot, finrank_top, finrank_bot, add_zero]
  have hVfin : Module.finrank 𝕜 V = Module.finrank 𝕜 X - 1 := by omega
  have hUcl : IsClosed (U : Set X) := U.isClosed_of_finiteDimensional
  have hVcl : IsClosed (V : Set X) := V.isClosed_of_finiteDimensional
  have hTop : U.IsTopCompl V := hUV.isTopCompl_of_isClosed_of_finiteDimensional hUcl
  rcases hPrim U V hUcl hVcl hTop with ⟨⟨eU⟩⟩ | ⟨⟨eV⟩⟩
  · have := eU.toLinearEquiv.finrank_eq
    omega
  · have := eV.toLinearEquiv.finrank_eq
    omega

/-- Sharpness of the measure/infinite-dimensionality hypothesis: on the `2`-point counting
measure space, $L^p(\{0, 1\}, \mathrm{count}; \mathbb{K})$ has dimension `2` and is **not**
primary for any $1 \le p \le \infty$. -/
theorem not_isPrimary_Lp_count_fin_two (𝕜 : Type u) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ IsPrimary 𝕜 (MeasureTheory.Lp 𝕜 p (MeasureTheory.Measure.count : Measure (Fin 2))) := by
  let μ : Measure (Fin 2) := MeasureTheory.Measure.count
  have hmem : ∀ f : Fin 2 → 𝕜, MeasureTheory.MemLp f p μ := fun f ↦
    MeasureTheory.MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable
      (‖f 0‖ + ‖f 1‖) (ae_of_all μ fun i ↦ by fin_cases i <;> simp [norm_nonneg])
  let equivFun : MeasureTheory.Lp 𝕜 p μ ≃ₗ[𝕜] (Fin 2 → 𝕜) :=
    { toFun := fun g ↦ (g : Fin 2 → 𝕜)
      invFun := fun f ↦ (hmem f).toLp f
      left_inv := fun g ↦ Lp.ext (MeasureTheory.MemLp.coeFn_toLp (hmem (g : Fin 2 → 𝕜)))
      right_inv := fun f ↦ funext fun i ↦
        (MeasureTheory.Measure.ae_count_iff.1 (MeasureTheory.MemLp.coeFn_toLp (hmem f))) i
      map_add' := fun g₁ g₂ ↦ funext fun i ↦
        (MeasureTheory.Measure.ae_count_iff.1 (Lp.coeFn_add g₁ g₂)) i
      map_smul' := fun c g ↦ funext fun i ↦
        (MeasureTheory.Measure.ae_count_iff.1 (Lp.coeFn_smul c g)) i }
  have : FiniteDimensional 𝕜 (MeasureTheory.Lp 𝕜 p μ) :=
    equivFun.symm.finiteDimensional
  have hfin : Module.finrank 𝕜 (MeasureTheory.Lp 𝕜 p μ) = 2 := by
    simpa [Module.finrank_pi, Fintype.card_fin] using equivFun.finrank_eq
  exact not_isPrimary_of_two_le_finrank hfin.ge

/-- Sharpness of `p ≠ q` in `NormedSpace.equiv_lpUnitInterval_of_isTopCompl_of_equiv`:
when `q = p`, splitting $L^p[0, 1] = \{0\} \oplus_{\mathrm{top}} L^p[0, 1]$ on both copies gives
$X_2 \cong L^p[0, 1] \cong Y_2$ while $X_1 = \{0\}$ is not isomorphic to $L^p[0, 1]$. -/
theorem exists_isTopCompl_lpUnitInterval_not_equiv_of_eq (𝕜 : Type u) [RCLike 𝕜]
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (X₁ X₂ Y₁ Y₂ : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))),
      IsClosed (X₁ : Set (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))) ∧
      IsClosed (X₂ : Set (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))) ∧
      X₁.IsTopCompl X₂ ∧
      IsClosed (Y₁ : Set (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))) ∧
      IsClosed (Y₂ : Set (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))) ∧
      Y₁.IsTopCompl Y₂ ∧
      Nonempty (X₂ ≃L[𝕜] Y₂) ∧
      ¬ Nonempty (X₁ ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)) := by
  let E := MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)
  refine ⟨⊥, ⊤, ⊥, ⊤, isClosed_singleton, isClosed_univ, Submodule.isTopCompl_bot_top,
    isClosed_singleton, isClosed_univ, Submodule.isTopCompl_bot_top,
    ⟨ContinuousLinearEquiv.refl 𝕜 (⊤ : Submodule 𝕜 E)⟩, ?_⟩
  rintro ⟨e⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).2 hp).le
  have hinf : ¬ FiniteDimensional 𝕜 E :=
    MeasureTheory.not_finiteDimensional_lpUnitInterval 𝕜 hp1
  exact hinf e.toLinearEquiv.finiteDimensional

/-- Sharpness of `q ≠ 2` in `NormedSpace.equiv_lpUnitInterval_of_isTopCompl_of_equiv`:
for every $p > 1$, $L^p[0, 1]$ splits as $X_1 \oplus_{\mathrm{top}} X_2$ with $X_2 \cong
L^2[0, 1]$ (via the Rademacher embedding), and splitting $L^2[0, 1] = \{0\} \oplus_{\mathrm{top}}
L^2[0, 1]$ gives $X_2 \cong Y_2$ while $Y_1 = \{0\}$ is not isomorphic to $L^2[0, 1]$. -/
theorem exists_isTopCompl_lpUnitInterval_not_equiv_of_eq_two (𝕜 : Type u) [RCLike 𝕜]
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (X₁ X₂ : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)))
      (Y₁ Y₂ : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 2)),
      IsClosed (X₁ : Set (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))) ∧
      IsClosed (X₂ : Set (MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))) ∧
      X₁.IsTopCompl X₂ ∧
      IsClosed (Y₁ : Set (MeasureTheory.lpUnitInterval 𝕜 2)) ∧
      IsClosed (Y₂ : Set (MeasureTheory.lpUnitInterval 𝕜 2)) ∧
      Y₁.IsTopCompl Y₂ ∧
      Nonempty (X₂ ≃L[𝕜] Y₂) ∧
      ¬ Nonempty (Y₁ ≃L[𝕜] MeasureTheory.lpUnitInterval 𝕜 2) := by
  have hp' : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).2 hp
  obtain ⟨W, hWcl, ⟨P, hP⟩, ⟨eW⟩⟩ :=
    MeasureTheory.exists_closedComplemented_equiv_lp_two_lpUnitInterval 𝕜 hp' ENNReal.ofReal_ne_top
  obtain ⟨eL2_seq⟩ := MeasureTheory.nonempty_lpUnitInterval_two_equiv_lp_two 𝕜
  let eTop2 : MeasureTheory.lpUnitInterval 𝕜 2 ≃L[𝕜]
      (⊤ : Submodule 𝕜 (MeasureTheory.lpUnitInterval 𝕜 2)) :=
    { toLinearEquiv :=
        (Submodule.topEquiv (R := 𝕜) (M := MeasureTheory.lpUnitInterval 𝕜 2)).symm
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  have hW_compl : P.ker.IsTopCompl W := by
    have hcomp : IsCompl P.ker W := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff, eq_bot_iff]
        intro x hx
        rw [Submodule.mem_inf] at hx
        have hPx : P x = 0 := hx.1
        have hWmem : (⟨x, hx.2⟩ : W) = 0 := by
          rw [← hP ⟨x, hx.2⟩]
          exact hPx
        exact congrArg Subtype.val hWmem
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have hxW : (P x : MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)) ∈ W := (P x).2
        have hxKer : x - (P x : MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)) ∈ P.ker := by
          change P (x - (P x : MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))) = 0
          rw [map_sub,
            show P (P x : MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p)) = P x from hP (P x),
            sub_self]
        rw [← sub_add_cancel x (P x : MeasureTheory.lpUnitInterval 𝕜 (ENNReal.ofReal p))]
        exact Submodule.add_mem_sup hxKer hxW
    exact (Submodule.isTopCompl_iff_isCompl_isClosed).2 ⟨hcomp, P.isClosed_ker, hWcl⟩
  refine ⟨P.ker, W, ⊥, ⊤, P.isClosed_ker, hWcl, hW_compl,
    isClosed_singleton, isClosed_univ, Submodule.isTopCompl_bot_top,
    ⟨eW.trans (eL2_seq.symm.trans eTop2)⟩, ?_⟩
  rintro ⟨e⟩
  have hinf : ¬ FiniteDimensional 𝕜 (MeasureTheory.lpUnitInterval 𝕜 2) :=
    MeasureTheory.not_finiteDimensional_lpUnitInterval 𝕜 (by norm_num)
  exact hinf e.toLinearEquiv.finiteDimensional

end BaseCaseAndSharpness

end NormedSpace

end
