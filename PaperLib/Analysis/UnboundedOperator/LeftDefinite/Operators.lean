/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.LeftDefinite.Spaces

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.PSeries
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Left-Definite Operators, Spectral Stability, and Eigenbasis Persistence

This module develops the Littlejohn–Wellman theory of the `r`-th left-definite operator
`PaperLib.LinearPMap.leftDefiniteOperator` associated with a strictly positive lower-semibounded
self-adjoint operator `A : H →ₗ.[ℂ] H` (`A.HasLowerBound k` with `0 < k`) on a complex Hilbert
space `H`, acting in the left-definite Hilbert space
`PaperLib.LinearPMap.LeftDefiniteSpace A hA hk hA_lb r hr` (defined in
`PaperLib.Analysis.UnboundedOperator.LeftDefinite.Spaces`).

## Main declarations

* `PaperLib.LinearPMap.leftDefiniteOperator`, `PaperLib.LinearPMap.leftDefiniteOperator_def`:
  the `r`-th left-definite operator `A_r = U_r⁻¹ A U_r` on
  `LeftDefiniteSpace A hA hk hA_lb r hr`.
* `PaperLib.LinearPMap.isSelfAdjoint_leftDefiniteOperator`,
  `PaperLib.LinearPMap.hasLowerBound_leftDefiniteOperator`: self-adjointness and lower-bound
  preservation.
* `PaperLib.LinearPMap.mem_leftDefiniteOperator_domain_iff`,
  `PaperLib.LinearPMap.mem_leftDefiniteOperator_one_domain_iff`,
  `PaperLib.LinearPMap.mem_leftDefiniteOperator_two_domain_iff`,
  `PaperLib.LinearPMap.coe_mem_domain_of_mem_leftDefiniteOperator_domain`,
  `PaperLib.LinearPMap.leftDefiniteOperator_apply_eq`: exact domain characterization
  `dom(A_r) = dom(A^((r + 2) / 2))` and restriction law `(A_r x : H) = A x` for every `r > 0`.
* `PaperLib.LinearPMap.rpowCoreSubmodule`,
  `PaperLib.LinearPMap.hasCore_leftDefiniteOperator_rpow`,
  `PaperLib.LinearPMap.closure_domRestrict_leftDefiniteOperator_eq`: graph-closure core theorem
  showing that `dom(A^p)` (`p ≥ (r + 2) / 2`, e.g. `p = 2` for `0 < r ≤ 2`) is a graph core for
  `A_r`.
* `PaperLib.LinearPMap.surjective_toAmbientCLM_and_leftDefiniteOperator_domain_eq_top`:
  Littlejohn–Wellman bounded triviality theorem (`A.domain = ⊤` implies `toAmbientCLM` surjective
  and `dom(A_r) = ⊤`).
* `PaperLib.LinearPMap.spectrum_leftDefiniteOperator`,
  `PaperLib.LinearPMap.resolventSet_leftDefiniteOperator`,
  `PaperLib.LinearPMap.pointSpectrum_leftDefiniteOperator`,
  `PaperLib.LinearPMap.continuousSpectrum_leftDefiniteOperator`,
  `PaperLib.LinearPMap.discreteSpectrum_leftDefiniteOperator`,
  `PaperLib.LinearPMap.nonDiscreteSpectrum_leftDefiniteOperator`,
  `PaperLib.LinearPMap.rank_ker_smulSub_leftDefiniteOperator`,
  `PaperLib.LinearPMap.finrank_ker_smulSub_leftDefiniteOperator`: spectral and multiplicity
  stability.
* `PaperLib.LinearPMap.leftDefiniteHilbertBasis`,
  `PaperLib.LinearPMap.leftDefiniteHilbertBasis_spec`: eigenbasis persistence from `H` to
  `LeftDefiniteSpace`.
* `PaperLib.LinearPMap.succDiagDomain`, `PaperLib.LinearPMap.succDiagPMap`,
  `PaperLib.LinearPMap.isSelfAdjoint_succDiagPMap`,
  `PaperLib.LinearPMap.hasLowerBound_one_succDiagPMap`,
  `PaperLib.LinearPMap.exists_notMem_succDiagPMap_domain`,
  `PaperLib.LinearPMap.succDiagPMap_strict_domain_hierarchy`,
  `PaperLib.LinearPMap.succDiagPMap_one_half_strict_domain_hierarchy`: concrete unbounded witness
  on `ℓ²(ℕ, ℂ)` exhibiting `D((succDiagPMap)_r) ⊊ D(succDiagPMap) ⊊ V_r` with dense embedding
  `D(succDiagPMap) ↪ H_r` for `0 < r < 2` (and at `r = 1 / 2`).

## References

* L. L. Littlejohn and R. Wellman, *A General Left-Definite Theory for Certain Self-Adjoint
  Operators with Applications to Differential Equations*, J. Differential Equations **181**
  (2002), 280–339.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Submodule Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal
open LinearPMap

namespace PaperLib.LinearPMap

/-! ### Left-Definite Operators, Spectral Stability, and Eigenbasis Persistence -/

section LeftDefiniteOperatorSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma rpow_apply_congr_exp' {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {p q : ℝ} (hpq : p = q) {v : H}
    (hv_p : v ∈ (A.rpow hA hA_nn p).domain) (hv_q : v ∈ (A.rpow hA hA_nn q).domain) :
    A.rpow hA hA_nn p ⟨v, hv_p⟩ = A.rpow hA hA_nn q ⟨v, hv_q⟩ := by
  subst hpq; rfl

/-- The `r`-th **left-definite operator** `A_r = U_r⁻¹ A U_r` on
`LeftDefiniteSpace A hA hk hA_lb r hr`, obtained by transporting `A` along the unitary isomorphism
`(LeftDefiniteSpace.toHilbertEquiv).symm : H ≃ₗᵢ[ℂ] H_r`. -/
def leftDefiniteOperator (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) (r : ℝ) (hr : 0 < r) :
    LeftDefiniteSpace A hA hk hA_lb r hr →ₗ.[ℂ] LeftDefiniteSpace A hA hk hA_lb r hr :=
  unitaryConj
    (LeftDefiniteSpace.toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
      (r := r) (hr := hr)).symm A

theorem leftDefiniteOperator_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) (r : ℝ) (hr : 0 < r) :
    leftDefiniteOperator A hA hk hA_lb r hr =
      unitaryConj
        (LeftDefiniteSpace.toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
          (r := r) (hr := hr)).symm A := by rfl

/-- Every left-definite operator `A_r` is self-adjoint on `H_r`. -/
theorem isSelfAdjoint_leftDefiniteOperator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    IsSelfAdjoint (leftDefiniteOperator A hA hk hA_lb r hr) :=
  isSelfAdjoint_unitaryConj hA

/-- Every left-definite operator `A_r` has the same lower bound `k` on `H_r` as `A` on `H`. -/
theorem hasLowerBound_leftDefiniteOperator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    (leftDefiniteOperator A hA hk hA_lb r hr).HasLowerBound k :=
  (hasLowerBound_unitaryConj_iff _ A k).mpr hA_lb

/-- **Domain power law for `A_r`:** `x ∈ dom(A_r)` if and only if `(x : H) ∈ dom(A^((r + 2) / 2))`.
-/
theorem mem_leftDefiniteOperator_domain_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r)
    (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    x ∈ (leftDefiniteOperator A hA hk hA_lb r hr).domain ↔
      (x : H) ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) ((r + 2) / 2)).domain := by
  rw [leftDefiniteOperator_def, mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, LeftDefiniteSpace.toHilbertEquiv_apply]
  have hexp : 1 + r / 2 = (r + 2) / 2 := by ring
  rw [← hexp, mem_rpow_add_domain_iff hA hk hA_lb zero_le_one (half_pos hr).le,
    rpow_one hA (hA_lb.isNonnegative hk.le)]
  exact ⟨fun h ↦ ⟨x.toSubspace.2, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Specialization of `mem_leftDefiniteOperator_domain_iff` at `r = 1`:
`x ∈ dom(A_1) ↔ (x : H) ∈ dom(A^(3 / 2))`. -/
theorem mem_leftDefiniteOperator_one_domain_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k)
    (x : LeftDefiniteSpace A hA hk hA_lb 1 zero_lt_one) :
    x ∈ (leftDefiniteOperator A hA hk hA_lb 1 zero_lt_one).domain ↔
      (x : H) ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) (3 / 2)).domain := by
  rw [mem_leftDefiniteOperator_domain_iff, show (1 + 2 : ℝ) / 2 = 3 / 2 by norm_num]

/-- Specialization of `mem_leftDefiniteOperator_domain_iff` at `r = 2`:
`x ∈ dom(A_2) ↔ (x : H) ∈ dom(A^2)`. -/
theorem mem_leftDefiniteOperator_two_domain_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k)
    (x : LeftDefiniteSpace A hA hk hA_lb 2 two_pos) :
    x ∈ (leftDefiniteOperator A hA hk hA_lb 2 two_pos).domain ↔
      (x : H) ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) 2).domain := by
  rw [mem_leftDefiniteOperator_domain_iff, show (2 + 2 : ℝ) / 2 = 2 by norm_num]

/-- Every vector in `dom(A_r)` (`r > 0`) belongs to the ambient operator domain `A.domain`!
Indeed `(r + 2) / 2 > 1` whenever `r > 0`, so `dom(A_r) = dom(A^((r + 2) / 2)) ⊆ dom(A)` for ALL
`r > 0`. -/
theorem coe_mem_domain_of_mem_leftDefiniteOperator_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {k : ℝ} (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r)
    {x : LeftDefiniteSpace A hA hk hA_lb r hr}
    (hx : x ∈ (leftDefiniteOperator A hA hk hA_lb r hr).domain) :
    (x : H) ∈ A.domain := by
  have hx_pow := (mem_leftDefiniteOperator_domain_iff hA hk hA_lb hr x).mp hx
  have hle : (1 : ℝ) ≤ (r + 2) / 2 := by linarith
  have hx1 := rpow_domain_le_of_le hA (hA_lb.isNonnegative hk.le) zero_lt_one hle hx_pow
  rwa [rpow_one hA (hA_lb.isNonnegative hk.le)] at hx1

/-- **Restriction law for `A_r`:** for ALL `r > 0` and `x ∈ dom(A_r)`, `(x : H) ∈ A.domain` and
`(A_r x : H) = A ⟨(x : H), ...⟩`. Thus `A_r` always acts as the restriction of `A` to
`dom(A^((r + 2) / 2))`. -/
theorem leftDefiniteOperator_apply_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r)
    (x : (leftDefiniteOperator A hA hk hA_lb r hr).domain) :
    ((leftDefiniteOperator A hA hk hA_lb r hr x :
      LeftDefiniteSpace A hA hk hA_lb r hr) : H) =
      A ⟨((x : LeftDefiniteSpace A hA hk hA_lb r hr) : H),
        coe_mem_domain_of_mem_leftDefiniteOperator_domain hA hk hA_lb hr x.2⟩ := by
  have hx_pow : ((x : LeftDefiniteSpace A hA hk hA_lb r hr) : H) ∈
      (A.rpow hA (hA_lb.isNonnegative hk.le) ((r + 2) / 2)).domain :=
    (mem_leftDefiniteOperator_domain_iff hA hk hA_lb hr x.1).mp x.2
  have hexp1 : 1 + r / 2 = (r + 2) / 2 := by ring
  have hexp2 : r / 2 + 1 = (r + 2) / 2 := by ring
  have hmem1 : ((x : LeftDefiniteSpace A hA hk hA_lb r hr) : H) ∈
      (A.rpow hA (hA_lb.isNonnegative hk.le) (1 + r / 2)).domain := hexp1.symm ▸ hx_pow
  have hmem2 : ((x : LeftDefiniteSpace A hA hk hA_lb r hr) : H) ∈
      (A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2 + 1)).domain := hexp2.symm ▸ hx_pow
  obtain ⟨hx_half, hAx_half⟩ :=
    (mem_rpow_add_domain_iff hA hk hA_lb zero_le_one (half_pos hr).le _).mp hmem1
  obtain ⟨hx_one, hAx_one⟩ :=
    (mem_rpow_add_domain_iff hA hk hA_lb (half_pos hr).le zero_le_one _).mp hmem2
  have h1 := rpow_rpow_apply hA hk hA_lb zero_le_one (half_pos hr).le hx_half hAx_half
  have h2 := rpow_rpow_apply hA hk hA_lb (half_pos hr).le zero_le_one hx_one hAx_one
  have heq12 : A.rpow hA (hA_lb.isNonnegative hk.le) (1 + r / 2) ⟨_, hmem1⟩ =
      A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2 + 1) ⟨_, hmem2⟩ :=
    rpow_apply_congr_exp' hA (hA_lb.isNonnegative hk.le) (add_comm 1 (r / 2)) hmem1 hmem2
  have hcomm : A.rpow hA (hA_lb.isNonnegative hk.le) 1
        ⟨A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) ⟨_, hx_half⟩, hAx_half⟩ =
      A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2)
        ⟨A.rpow hA (hA_lb.isNonnegative hk.le) 1 ⟨_, hx_one⟩, hAx_one⟩ :=
    h1.trans (heq12.trans h2.symm)
  set Ur := LeftDefiniteSpace.toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
    (r := r) (hr := hr)
  have happ : leftDefiniteOperator A hA hk hA_lb r hr x =
      Ur.symm (A ⟨Ur x.1, (mem_unitaryConj_domain_iff).mp x.2⟩) :=
    unitaryConj_apply Ur.symm A x
  rw [happ, LeftDefiniteSpace.coe_toHilbertEquiv_symm_apply]
  have hUr_x : Ur x.1 = A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) ⟨_, hx_half⟩ :=
    LeftDefiniteSpace.toHilbertEquiv_apply x.1
  have hA1 : A ⟨Ur x.1, (mem_unitaryConj_domain_iff).mp x.2⟩ =
      A.rpow hA (hA_lb.isNonnegative hk.le) 1
        ⟨A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) ⟨_, hx_half⟩, hAx_half⟩ :=
    (_root_.LinearPMap.dExt_iff.mp (rpow_one hA (hA_lb.isNonnegative hk.le)).symm).choose_spec hUr_x
  rw [hA1, hcomm, invRpow_rpow_apply hA hk hA_lb (half_pos hr).le]
  exact (_root_.LinearPMap.dExt_iff.mp (rpow_one hA (hA_lb.isNonnegative hk.le))).choose_spec rfl

/-- Graph-core submodule inside `LeftDefiniteSpace A hA hk hA_lb r hr` consisting of vectors lying
in `dom(A^p)` (`p ≥ (r + 2) / 2`, e.g. `p = 2` when `0 < r ≤ 2`). -/
def rpowCoreSubmodule {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {r p : ℝ} (hr : 0 < r) :
    Submodule ℂ (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  ((A.rpow hA (hA_lb.isNonnegative hk.le) p).domain).comap
    (LeftDefiniteSpace.toAmbientCLM (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
      (r := r) (hr := hr)).toLinearMap

@[simp]
theorem mem_rpowCoreSubmodule_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {r p : ℝ} (hr : 0 < r)
    (x : LeftDefiniteSpace A hA hk hA_lb r hr) :
    x ∈ rpowCoreSubmodule hA hk hA_lb (p := p) hr ↔
      (x : H) ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) p).domain := by
  simp [rpowCoreSubmodule]

/-- **Graph-closure core theorem for `A_r`:** for any `p ≥ (r + 2) / 2` (in particular `p = 2`
when `0 < r ≤ 2`, covering `0 < r < 1` and `r = 1`), `dom(A^p)` is a graph core of `A_r`:
`(A_r.domRestrict (rpowCoreSubmodule ...)).closure = A_r`. -/
theorem hasCore_leftDefiniteOperator_rpow {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r p : ℝ} (hr : 0 < r)
    (hp : (r + 2) / 2 ≤ p) :
    (leftDefiniteOperator A hA hk hA_lb r hr).HasCore
      (rpowCoreSubmodule hA hk hA_lb (p := p) hr) := by
  set Ar := leftDefiniteOperator A hA hk hA_lb r hr
  set S := rpowCoreSubmodule hA hk hA_lb (p := p) hr
  set Ur := LeftDefiniteSpace.toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
    (r := r) (hr := hr)
  set P := A.spectralPVM hA
  have hAr_sa : IsSelfAdjoint Ar := isSelfAdjoint_leftDefiniteOperator hA hk hA_lb hr
  have hS_le : S ≤ Ar.domain := fun x hx ↦
    (mem_leftDefiniteOperator_domain_iff hA hk hA_lb hr x).mpr
      (rpow_domain_le_of_le hA (hA_lb.isNonnegative hk.le) (by positivity) hp
        ((mem_rpowCoreSubmodule_iff hA hk hA_lb hr x).mp hx))
  refine (hAr_sa.isClosed.hasCore_iff_graph_subset_closure hS_le).mpr ?_
  rintro ⟨x, y⟩ hxy
  obtain ⟨u, rfl, rfl⟩ := Ar.mem_graph_iff.mp hxy
  have hzu_dom : Ur u.1 ∈ A.domain := (mem_unitaryConj_domain_iff).mp u.2
  set z : A.domain := ⟨Ur u.1, hzu_dom⟩
  have hAr_u : Ar u = Ur.symm (A z) := unitaryConj_apply Ur.symm A u
  let Pn (n : ℕ) : H →L[ℂ] H := P.proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc
  let x_seq (n : ℕ) : LeftDefiniteSpace A hA hk hA_lb r hr := Ur.symm (Pn n (z : H))
  have hx_S (n : ℕ) : x_seq n ∈ S := by
    rw [mem_rpowCoreSubmodule_iff]
    have hadd : (p - r / 2) + r / 2 = p := by ring
    have hpos_diff : 0 ≤ p - r / 2 := by linarith
    rw [← hadd, mem_rpow_add_domain_iff hA hk hA_lb hpos_diff (half_pos hr).le]
    have hmem_half : (x_seq n : H) ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2)).domain :=
      (x_seq n).toSubspace.2
    refine ⟨hmem_half, ?_⟩
    have hval : A.rpow hA (hA_lb.isNonnegative hk.le) (r / 2) ⟨(x_seq n : H), hmem_half⟩ =
        Pn n (z : H) :=
      (LeftDefiniteSpace.toHilbertEquiv_apply (x_seq n)).symm.trans
        (Ur.apply_symm_apply (Pn n (z : H)))
    rw [hval, rpow_def]
    exact spectralProj_Icc_mem_borelFunc_domain hA (measurable_max_zero_rpow (p - r / 2))
      ⟨max (n : ℝ) 0 ^ (p - r / 2), fun t ht ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right t 0) _)]
        exact Real.rpow_le_rpow (le_max_right t 0) (max_le_max_right 0 ht.2) hpos_diff⟩ (z : H)
  have hx_lim : Tendsto x_seq atTop (𝓝 u.1) := by
    have h1 := (Ur.symm.continuous.tendsto (z : H)).comp (tendsto_spectralProj_Icc hA (z : H))
    simpa only [Function.comp_def, z, Ur.symm_apply_apply] using h1
  have hP_comm (n : ℕ) : A ⟨Pn n (z : H), spectralProj_Icc_mem_domain hA n (z : H)⟩ =
      Pn n (A z) := by
    set w : H := (-I) • (z : H) - A z
    have hz_res : (z : H) = A.resolvent (-I) w :=
      (resolvent_smul_sub_apply hA.neg_I_mem_resolventSet z).symm
    have hI : (-I).im ≠ 0 := by simp
    have hcomm_res : Pn n (A.resolvent (-I) w) = A.resolvent (-I) (Pn n w) := by
      rw [← spectralPVM_resolvent hA hI]
      change P.proj _ _ (P.integral _ w) = P.integral _ (P.proj _ _ w)
      rw [← P.integral_indicator measurableSet_Icc]
      have hmul : P.integral (BoundedBorelFunction.indicator (Set.Icc (-(n : ℝ)) n)
            measurableSet_Icc 1) * P.integral (resolventSymbol (-I) hI) =
          P.integral (resolventSymbol (-I) hI) *
            P.integral (BoundedBorelFunction.indicator (Set.Icc (-(n : ℝ)) n)
              measurableSet_Icc 1) := by
        rw [← map_mul, ← map_mul, mul_comm]
      exact congrArg (fun T : H →L[ℂ] H ↦ T w) hmul
    have hPn_z : Pn n (z : H) = A.resolvent (-I) (Pn n w) := by rw [hz_res, hcomm_res]
    have hsub : (⟨Pn n (z : H), spectralProj_Icc_mem_domain hA n (z : H)⟩ : A.domain) =
        ⟨A.resolvent (-I) (Pn n w), resolvent_mem_domain hA.neg_I_mem_resolventSet (Pn n w)⟩ :=
      Subtype.ext hPn_z
    rw [hsub, apply_resolvent hA.neg_I_mem_resolventSet, ← hPn_z]
    dsimp only [w]
    rw [(Pn n).map_sub, (Pn n).map_smul]
    module
  have hmem_domR (n : ℕ) : x_seq n ∈ (Ar.domRestrict S).domain :=
    Submodule.mem_inf.mpr ⟨hx_S n, hS_le (hx_S n)⟩
  have hy_lim : Tendsto (fun n : ℕ ↦ (Ar.domRestrict S) ⟨x_seq n, hmem_domR n⟩)
      atTop (𝓝 (Ar u)) := by
    have heq (n : ℕ) : (Ar.domRestrict S) ⟨x_seq n, hmem_domR n⟩ =
        Ur.symm (Pn n (A z)) := by
      have hdomR : (Ar.domRestrict S) ⟨x_seq n, hmem_domR n⟩ =
          Ar ⟨x_seq n, hS_le (hx_S n)⟩ :=
        Ar.domRestrict_le.2 (y := ⟨x_seq n, hS_le (hx_S n)⟩) rfl
      rw [hdomR, show Ar ⟨x_seq n, hS_le (hx_S n)⟩ =
          Ur.symm (A ⟨Ur (x_seq n), (mem_unitaryConj_domain_iff).mp (hS_le (hx_S n))⟩) from
          unitaryConj_apply Ur.symm A ⟨x_seq n, hS_le (hx_S n)⟩]
      congr 1
      have hsub : (⟨Ur (x_seq n), (mem_unitaryConj_domain_iff).mp (hS_le (hx_S n))⟩ : A.domain) =
          ⟨Pn n (z : H), spectralProj_Icc_mem_domain hA n (z : H)⟩ :=
        Subtype.ext (Ur.apply_symm_apply _)
      rw [hsub, hP_comm n]
    simp_rw [heq, hAr_u]
    exact (Ur.symm.continuous.tendsto (A z)).comp (tendsto_spectralProj_Icc hA (A z))
  exact mem_closure_of_tendsto (hx_lim.prodMk_nhds hy_lim)
    (Eventually.of_forall fun n ↦ (Ar.domRestrict S).mem_graph ⟨x_seq n, hmem_domR n⟩)

/-- Explicit closure equation `(A_r.domRestrict S).closure = A_r` on `dom(A^p)` for any
`p ≥ (r + 2) / 2` (in particular `p = 2` for `0 < r ≤ 2`). -/
theorem closure_domRestrict_leftDefiniteOperator_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {k : ℝ} (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r p : ℝ} (hr : 0 < r)
    (hp : (r + 2) / 2 ≤ p) :
    ((leftDefiniteOperator A hA hk hA_lb r hr).domRestrict
      (rpowCoreSubmodule hA hk hA_lb (p := p) hr)).closure =
      leftDefiniteOperator A hA hk hA_lb r hr :=
  (hasCore_leftDefiniteOperator_rpow hA hk hA_lb hr hp).closure_eq

/-- **Bounded triviality of left-definite spaces and operators (Littlejohn–Wellman Theorem 3.4):**
if `A` is everywhere defined (`A.domain = ⊤`), then `toAmbientCLM : H_r →L[ℂ] H` is surjective
(a topological linear isomorphism onto `H`) and `(A_r).domain = ⊤` for every `r > 0`. -/
theorem surjective_toAmbientCLM_and_leftDefiniteOperator_domain_eq_top {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k) (hA_lb : A.HasLowerBound k)
    (hdom_top : A.domain = ⊤) {r : ℝ} (hr : 0 < r) :
    Function.Surjective
        (LeftDefiniteSpace.toAmbientCLM (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
          (r := r) (hr := hr)) ∧
      (leftDefiniteOperator A hA hk hA_lb r hr).domain = ⊤ := by
  have hrpow_top : ∀ p : ℝ, 0 < p →
      (A.rpow hA (hA_lb.isNonnegative hk.le) p).domain = ⊤ := by
    intro p hp
    obtain ⟨m, hm⟩ := exists_nat_gt p
    have hm_dom : ∀ n : ℕ, 1 ≤ n →
        (A.rpow hA (hA_lb.isNonnegative hk.le) (n : ℝ)).domain = ⊤ := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [Nat.cast_one, rpow_one, hdom_top]
      | succ n hn ih =>
        rw [eq_top_iff]; intro x _
        rw [Nat.cast_add, Nat.cast_one,
          mem_rpow_add_domain_iff hA hk hA_lb (Nat.cast_nonneg n) zero_le_one]
        have hx1 : x ∈ (A.rpow hA (hA_lb.isNonnegative hk.le) 1).domain := by
          rw [rpow_one, hdom_top]; trivial
        exact ⟨hx1, by rw [ih]; trivial⟩
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; subst h0; simp at hm; linarith)
    rw [eq_top_iff]; intro x _
    exact rpow_domain_le_of_le hA (hA_lb.isNonnegative hk.le) hp hm.le
      (by rw [hm_dom m hm1]; trivial)
  refine ⟨fun y ↦ ⟨⟨⟨y, by rw [hrpow_top (r / 2) (half_pos hr)]; trivial⟩⟩,
    LeftDefiniteSpace.toAmbientCLM_apply _⟩, ?_⟩
  rw [eq_top_iff]; intro x _
  rw [mem_leftDefiniteOperator_domain_iff]
  rw [hrpow_top ((r + 2) / 2) (by positivity)]; trivial

/-! #### Spectral and Multiplicity Stability of `A_r` -/

@[simp]
theorem spectrum_leftDefiniteOperator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k)
    (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    (leftDefiniteOperator A hA hk hA_lb r hr).spectrum = A.spectrum :=
  spectrum_unitaryConj _ A

@[simp]
theorem resolventSet_leftDefiniteOperator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    (leftDefiniteOperator A hA hk hA_lb r hr).resolventSet = A.resolventSet :=
  resolventSet_unitaryConj _ A

@[simp]
theorem pointSpectrum_leftDefiniteOperator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    (leftDefiniteOperator A hA hk hA_lb r hr).pointSpectrum = A.pointSpectrum :=
  pointSpectrum_unitaryConj _ A

@[simp]
theorem continuousSpectrum_leftDefiniteOperator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    (leftDefiniteOperator A hA hk hA_lb r hr).continuousSpectrum = A.continuousSpectrum :=
  continuousSpectrum_unitaryConj _ A

@[simp]
theorem discreteSpectrum_leftDefiniteOperator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    (leftDefiniteOperator A hA hk hA_lb r hr).discreteSpectrum = A.discreteSpectrum :=
  discreteSpectrum_unitaryConj _ A

@[simp]
theorem nonDiscreteSpectrum_leftDefiniteOperator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) :
    (leftDefiniteOperator A hA hk hA_lb r hr).nonDiscreteSpectrum = A.nonDiscreteSpectrum :=
  nonDiscreteSpectrum_unitaryConj _ A

/-- **Cardinal multiplicity stability:** `A_r` and `A` have identical cardinal eigenspace dimension
`Module.rank` at every scalar `z : ℂ` and every `r > 0`. -/
@[simp]
theorem rank_ker_smulSub_leftDefiniteOperator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Module.rank ℂ (LinearMap.ker ((leftDefiniteOperator A hA hk hA_lb r hr).smulSub z)) =
      Module.rank ℂ (LinearMap.ker (A.smulSub z)) :=
  rank_ker_smulSub_unitaryConj _ A z

/-- **Finite multiplicity stability:** `A_r` and `A` have identical finite eigenspace multiplicity
`Module.finrank` at every scalar `z : ℂ` and every `r > 0`. -/
@[simp]
theorem finrank_ker_smulSub_leftDefiniteOperator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Module.finrank ℂ (LinearMap.ker ((leftDefiniteOperator A hA hk hA_lb r hr).smulSub z)) =
      Module.finrank ℂ (LinearMap.ker (A.smulSub z)) :=
  finrank_ker_smulSub_unitaryConj _ A z

/-! #### Eigenbasis Persistence in Left-Definite Spaces -/

private lemma invRpow_eigenvector_of_hilbertBasis {ι : Type*} {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {k : ℝ} (hk : 0 < k) (hA_lb : A.HasLowerBound k)
    (b : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (heig : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : ℂ) • b i) :
    (∀ i, k ≤ lam i) ∧
      ∀ (p : ℝ) (hp : 0 ≤ p) (i : ι),
        invRpow A hA k hk p hp (b i) = ((lam i ^ (-p) : ℝ) : ℂ) • b i := by
  have hlam_ge : ∀ i, k ≤ lam i := fun i ↦ by
    obtain ⟨hi, hAi⟩ := heig i
    have hlb := hA_lb ⟨b i, hi⟩
    rw [hAi, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      b.orthonormal.norm_eq_one i] at hlb
    simpa using hlb
  refine ⟨hlam_ge, fun p hp i ↦ ?_⟩
  have hPVM : A.spectralPVM hA = ProjValMeasure.eigenbasisPVM b lam := by
    have hz : (-Complex.I).im ≠ 0 := by simp
    have h1 : A.spectralPVM hA = A.realSpectralPVM hA :=
      eq_realSpectralPVM_of_integral_resolvent hA (hz := hz)
        (by rw [← spectralPVM_resolvent hA hz]; congr 1; ext t; simp)
    rw [h1, realSpectralPVM_eq_eigenbasisPVM hA b heig]
  rw [invRpow_def, hPVM, ProjValMeasure.integral_eigenbasisPVM_basis, invRpowSymbol_apply,
    max_eq_left (hlam_ge i)]

/-- **Eigenbasis persistence (`leftDefiniteHilbertBasis`):** if `b : HilbertBasis ι ℂ H` consists
of eigenvectors of `A` with real eigenvalues `lam : ι → ℝ`, then transporting `b` via
`(toHilbertEquiv).symm` produces a `HilbertBasis ι ℂ (LeftDefiniteSpace ...)` whose `i`-th vector
has ambient value `(lam i) ^ (-r / 2) • b i` and is a normalized eigenvector of `A_r` with the
exact same eigenvalue `lam i`. -/
def leftDefiniteHilbertBasis {ι : Type*} {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) (r : ℝ) (hr : 0 < r)
    (b : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (_heig : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : ℂ) • b i) :
    HilbertBasis ι ℂ (LeftDefiniteSpace A hA hk hA_lb r hr) :=
  HilbertBasis.ofRepr
    ((LeftDefiniteSpace.toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
      (r := r) (hr := hr)).trans b.repr)

/-- Ambient vector formula and eigenvalue persistence for `leftDefiniteHilbertBasis`: each basis
vector has ambient value `(lam i ^ (-(r / 2))) • b i`, unnormalized `b i` lies in `H_r` with norm
`(lam i) ^ (r / 2)`, and every `leftDefiniteHilbertBasis` element lies in `dom(A_r)` with
`A_r (b_r i) = (lam i : ℂ) • b_r i`. -/
theorem leftDefiniteHilbertBasis_spec {ι : Type*} {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {k : ℝ}
    (hk : 0 < k) (hA_lb : A.HasLowerBound k) {r : ℝ} (hr : 0 < r)
    (b : HilbertBasis ι ℂ H) {lam : ι → ℝ}
    (heig : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : ℂ) • b i) (i : ι) :
    let br := leftDefiniteHilbertBasis hA hk hA_lb r hr b heig
    k ≤ lam i ∧
      ((br i : LeftDefiniteSpace A hA hk hA_lb r hr) : H) =
        ((lam i ^ (-(r / 2)) : ℝ) : ℂ) • b i ∧
      (∃ hmem : br i ∈ (leftDefiniteOperator A hA hk hA_lb r hr).domain,
        leftDefiniteOperator A hA hk hA_lb r hr ⟨br i, hmem⟩ = (lam i : ℂ) • br i) ∧
      ∃ φ : LeftDefiniteSpace A hA hk hA_lb r hr,
        (φ : H) = b i ∧ ‖φ‖ = lam i ^ (r / 2) := by
  classical
  intro br
  obtain ⟨hlam_ge, hinv⟩ := invRpow_eigenvector_of_hilbertBasis hA hk hA_lb b heig
  set Ur := LeftDefiniteSpace.toHilbertEquiv (A := A) (hA := hA) (hk := hk) (hA_lb := hA_lb)
    (r := r) (hr := hr)
  have hbr_eq : br i = Ur.symm (b i) := by
    apply Ur.injective
    rw [Ur.apply_symm_apply]
    apply b.repr.injective
    change (Ur.trans b.repr) ((Ur.trans b.repr).symm (lp.single 2 i (1 : ℂ))) = b.repr (b i)
    rw [LinearIsometryEquiv.apply_symm_apply, b.repr_self]
  have hcoe : ((br i : LeftDefiniteSpace A hA hk hA_lb r hr) : H) =
      ((lam i ^ (-(r / 2)) : ℝ) : ℂ) • b i := by
    rw [hbr_eq, LeftDefiniteSpace.coe_toHilbertEquiv_symm_apply, hinv (r / 2) (half_pos hr).le i]
  obtain ⟨hi_dom, hAi⟩ := heig i
  have hmem_Ar : br i ∈ (leftDefiniteOperator A hA hk hA_lb r hr).domain := by
    rw [hbr_eq, leftDefiniteOperator_def]
    exact map_mem_unitaryConj_domain Ur.symm A ⟨b i, hi_dom⟩
  have hAr_apply : leftDefiniteOperator A hA hk hA_lb r hr ⟨br i, hmem_Ar⟩ =
      (lam i : ℂ) • br i := by
    change unitaryConj Ur.symm A ⟨br i, hmem_Ar⟩ = (lam i : ℂ) • br i
    have hsub : (⟨br i, hmem_Ar⟩ : (unitaryConj Ur.symm A).domain) =
        ⟨Ur.symm (b i), map_mem_unitaryConj_domain Ur.symm A ⟨b i, hi_dom⟩⟩ :=
      Subtype.ext hbr_eq
    rw [hsub, unitaryConj_apply_map Ur.symm A ⟨b i, hi_dom⟩, hAi, Ur.symm.map_smul, ← hbr_eq]
  have hpos_lam : 0 < lam i := lt_of_lt_of_le hk (hlam_ge i)
  let φ : LeftDefiniteSpace A hA hk hA_lb r hr := ((lam i ^ (r / 2) : ℝ) : ℂ) • br i
  have hφ_coe : (φ : H) = b i := by
    rw [LeftDefiniteSpace.coe_smul, hcoe, smul_smul, ← Complex.ofReal_mul,
      ← Real.rpow_add hpos_lam, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_smul]
  have hφ_norm : ‖φ‖ = lam i ^ (r / 2) := by
    rw [norm_smul, br.orthonormal.norm_eq_one i, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos_lam.le _)]
  exact ⟨hlam_ge i, hcoe, ⟨hmem_Ar, hAr_apply⟩, ⟨φ, hφ_coe, hφ_norm⟩⟩

end LeftDefiniteOperatorSection

/-! ### Concrete Unbounded Witness on `ℓ²(ℕ, ℂ)` -/

section ConcreteWitness

/-- Domain submodule of the unbounded diagonal operator `succDiagPMap` (`n ↦ (n + 1) x_n`) on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
def succDiagDomain : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {x | Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) 2}
  zero_mem' := by
    rw [Set.mem_ofPred_eq,
      show (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (0 : lp (fun _ : ℕ ↦ ℂ) 2) n) = 0 by ext n; simp]
    exact (0 : lp (fun _ : ℕ ↦ ℂ) 2).2
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x + y) n) =
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) + (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * y n) by
      ext n; simp [mul_add]]
    exact hx.add hy
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (c • x) n) =
      c • (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) by ext n; simp [mul_left_comm]]
    exact hx.const_smul c

@[simp]
theorem mem_succDiagDomain_iff (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    x ∈ succDiagDomain ↔ Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) 2 := by rfl

/-- Concrete unbounded strictly positive self-adjoint operator `succDiagPMap` on `ℓ²(ℕ, ℂ)` acting
diagonally by `(succDiagPMap x)_n = (n + 1) x_n`. -/
def succDiagPMap : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain := succDiagDomain
  toFun :=
    { toFun := fun x ↦ ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n, x.2⟩
      map_add' := fun _ _ ↦ by ext n; exact mul_add _ _ _
      map_smul' := fun _ _ ↦ by ext n; exact mul_left_comm _ _ _ }

@[simp]
theorem succDiagPMap_domain : succDiagPMap.domain = succDiagDomain := by rfl

@[simp]
theorem succDiagPMap_apply (x : succDiagPMap.domain) (n : ℕ) :
    succDiagPMap x n = ((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n := by rfl

/-- `succDiagPMap` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_succDiagPMap : IsSelfAdjoint succDiagPMap := by
  have hsym : succDiagPMap.IsFormalAdjoint succDiagPMap := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext n
    simp only [succDiagPMap_apply, RCLike.inner_apply, map_mul, map_natCast]; ring
  refine isSelfAdjoint_of_surjective_sub_smul hsym (μ := 0) fun y ↦ ?_
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hy2 := (memℓp_gen_iff h2pos).mp y.2
  have hmem_x : Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ))⁻¹ * y n) 2 :=
    (memℓp_gen_iff h2pos).mpr <| hy2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv]
      have hle1 : ‖((n + 1 : ℕ) : ℂ)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
        rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n)
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hle1) 2
  let x : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ (((n + 1 : ℕ) : ℂ))⁻¹ * y n, hmem_x⟩
  have hx_dom : x ∈ succDiagPMap.domain := by
    rw [succDiagPMap_domain, mem_succDiagDomain_iff]
    have heq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) = (y : ℕ → ℂ) := funext fun n ↦ by
      change ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ))⁻¹ * y n) = y n
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul]
    rw [heq]; exact y.2
  refine ⟨⟨x, hx_dom⟩, ?_⟩
  dsimp only
  rw [RCLike.ofReal_zero, zero_smul, sub_zero]
  ext n
  rw [succDiagPMap_apply]
  change ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ))⁻¹ * y n) = y n
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul]

/-- `succDiagPMap` has strictly positive lower bound `1` on `ℓ²(ℕ, ℂ)`. -/
theorem hasLowerBound_one_succDiagPMap : succDiagPMap.HasLowerBound 1 := fun x ↦ by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm_sq : 1 * ‖(x : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 =
      ∑' n : ℕ, ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) n‖ ^ 2 := by
    rw [one_mul, ← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_tsum]
    simpa [inner_self_eq_norm_sq_to_K] using
      lp.inner_eq_tsum (𝕜 := ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (x : lp (fun _ : ℕ ↦ ℂ) 2)
  rw [hnorm_sq, lp.inner_eq_tsum, RCLike.re_to_complex, ← Complex.reCLM_apply,
    ContinuousLinearMap.map_tsum Complex.reCLM
      (lp.summable_inner (x : lp (fun _ : ℕ ↦ ℂ) 2) (succDiagPMap x))]
  have hsum1 : Summable fun n : ℕ ↦ ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) n‖ ^ 2 := by
    simpa using (memℓp_gen_iff h2pos).mp (x : lp (fun _ : ℕ ↦ ℂ) 2).2
  have hsum2 : Summable fun n : ℕ ↦
      Complex.reCLM ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2) n, succDiagPMap x n⟫_ℂ :=
    Complex.reCLM.summable (lp.summable_inner (x : lp (fun _ : ℕ ↦ ℂ) 2) (succDiagPMap x))
  refine hsum1.tsum_le_tsum (fun n ↦ ?_) hsum2
  rw [Complex.reCLM_apply, succDiagPMap_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  nlinarith [sq_nonneg ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) n‖]

/-- `succDiagPMap` is genuinely unbounded (`∃ x ∈ ℓ²(ℕ, ℂ), x ∉ succDiagPMap.domain`). -/
theorem exists_notMem_succDiagPMap_domain :
    ∃ x : lp (fun _ : ℕ ↦ ℂ) 2, x ∉ succDiagPMap.domain := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ))⁻¹) 2 := (memℓp_gen_iff h2pos).mpr <|
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_inv, Complex.norm_natCast, one_div,
        inv_pow]
  refine ⟨⟨fun n ↦ (((n + 1 : ℕ) : ℂ))⁻¹, hmem⟩, fun hdom ↦ ?_⟩
  rw [succDiagPMap_domain, mem_succDiagDomain_iff, memℓp_gen_iff h2pos,
    show (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ))⁻¹‖ ^ (2 : ℝ≥0∞).toReal) =
      fun _ : ℕ ↦ (1 : ℝ) by
      ext n; rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), norm_one,
        Real.one_rpow]] at hdom
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hdom.tendsto_atTop_zero)

private lemma spectralPVM_succDiagPMap :
    succDiagPMap.spectralPVM isSelfAdjoint_succDiagPMap =
      ProjValMeasure.eigenbasisPVM
        (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hb_eq (n : ℕ) : b n = lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 :=
    (b.repr_symm_single n).symm
  have heig : ∀ n : ℕ, ∃ hn : b n ∈ succDiagPMap.domain,
      succDiagPMap ⟨b n, hn⟩ = (((n + 1 : ℕ) : ℝ) : ℂ) • b n := fun n ↦ by
    have hn : b n ∈ succDiagPMap.domain := by
      rw [hb_eq, succDiagPMap_domain, mem_succDiagDomain_iff,
        memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      exact summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by
        simp [lp.single_apply, show m ≠ n by simpa using hm]
    refine ⟨hn, ?_⟩
    ext m; simp only [hb_eq, succDiagPMap_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_natCast]
    by_cases hmn : m = n <;> simp [lp.single_apply, hmn]
  have hz : (-Complex.I).im ≠ 0 := by simp
  have h1 : succDiagPMap.spectralPVM isSelfAdjoint_succDiagPMap =
      succDiagPMap.realSpectralPVM isSelfAdjoint_succDiagPMap :=
    eq_realSpectralPVM_of_integral_resolvent isSelfAdjoint_succDiagPMap (hz := hz)
      (by rw [← spectralPVM_resolvent isSelfAdjoint_succDiagPMap hz]; congr 1; ext t; simp)
  rw [h1, realSpectralPVM_eq_eigenbasisPVM isSelfAdjoint_succDiagPMap b heig]

private lemma mem_rpow_succDiagPMap_iff (p : ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    x ∈ (succDiagPMap.rpow isSelfAdjoint_succDiagPMap
      (hasLowerBound_one_succDiagPMap.isNonnegative zero_le_one) p).domain ↔
      Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 * p)) * ‖x n‖ ^ 2) := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  rw [mem_rpow_domain_iff, spectralPVM_succDiagPMap, ProjValMeasure.eigenbasisPVM_diag]
  have hf_meas : Measurable (fun r : ℝ ↦ ((max r 0) ^ p) ^ 2) :=
    (measurable_max_zero_rpow p).pow_const 2
  rw [Integrable, and_iff_right hf_meas.aestronglyMeasurable, HasFiniteIntegral,
    lintegral_sum_measure]
  have hterm (n : ℕ) :
      ∫⁻ a, ‖((max a 0) ^ p) ^ 2‖ₑ
        ∂((‖⟪b n, x⟫_ℂ‖ₑ ^ 2) • Measure.dirac ((n + 1 : ℕ) : ℝ)) =
        ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ (2 * p)) * ‖x n‖ ^ 2) := by
    have hb_in : ⟪b n, x⟫_ℂ = x n := by
      rw [← b.repr_apply_apply]
      rfl
    have hn0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [lintegral_smul_measure, lintegral_dirac' _ hf_meas.eNorm, hb_in,
      Real.eNorm_eq_ofReal (sq_nonneg _), max_eq_left hn0,
      ← Real.rpow_natCast (_ ^ p) 2, ← Real.rpow_mul hn0,
      show p * (2 : ℕ) = 2 * p by push_cast; ring,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), smul_eq_mul,
      mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg hn0 _)]
  rw [tsum_congr hterm, lt_top_iff_ne_top]
  let g : ℕ → NNReal := fun n ↦ ⟨(((n + 1 : ℕ) : ℝ) ^ (2 * p)) * ‖x n‖ ^ 2,
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)⟩
  have hcoe : (fun n : ℕ ↦ ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ (2 * p)) * ‖x n‖ ^ 2)) =
      fun n : ℕ ↦ (g n : ℝ≥0∞) := funext fun n ↦
    ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
  rw [hcoe]
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe

private lemma rpow_seq_mem_l2 {γ : ℝ} (hγ : 2 * γ < -1) :
    Memℓp (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ γ : ℝ) : ℂ)) 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine (memℓp_gen_iff h2pos).mpr ?_
  refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hγ)).congr fun n ↦ ?_
  have hn0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0, show γ * (2 : ℕ) = 2 * γ by push_cast; ring]

private lemma rpow_seq_term_eq (p γ : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ (2 * p) * ‖((((n + 1 : ℕ) : ℝ) ^ γ : ℝ) : ℂ)‖ ^ 2 =
      ((n + 1 : ℕ) : ℝ) ^ (2 * p + 2 * γ) := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
  congr 1; push_cast; ring

/-- **Strict domain hierarchy on `ℓ²(ℕ, ℂ)`:** for every `0 < r < 2` (and in particular at
`r = 1 / 2`), `succDiagPMap` exhibits the strict inclusions
`D((succDiagPMap)_r) ⊊ D(succDiagPMap) ⊊ V_r`, while `D(succDiagPMap)` is norm-dense in
`LeftDefiniteSpace succDiagPMap ... r`. -/
theorem succDiagPMap_strict_domain_hierarchy {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    let H_r := LeftDefiniteSpace succDiagPMap isSelfAdjoint_succDiagPMap zero_lt_one
      hasLowerBound_one_succDiagPMap r hr
    let A_r := leftDefiniteOperator succDiagPMap isSelfAdjoint_succDiagPMap zero_lt_one
      hasLowerBound_one_succDiagPMap r hr
    (∀ x : H_r, x ∈ A_r.domain → (x : lp (fun _ : ℕ ↦ ℂ) 2) ∈ succDiagPMap.domain) ∧
      (∃ y : succDiagPMap.domain,
        domainToLeftDefiniteOfLeTwo isSelfAdjoint_succDiagPMap zero_lt_one
          hasLowerBound_one_succDiagPMap hr hr2.le y ∉ A_r.domain) ∧
      (∃ z : H_r, (z : lp (fun _ : ℕ ↦ ℂ) 2) ∉ succDiagPMap.domain) ∧
      DenseRange (domainToLeftDefiniteOfLeTwo isSelfAdjoint_succDiagPMap zero_lt_one
        hasLowerBound_one_succDiagPMap hr hr2.le) := by
  intro H_r A_r
  refine ⟨fun x hx ↦ coe_mem_domain_of_mem_leftDefiniteOperator_domain isSelfAdjoint_succDiagPMap
    zero_lt_one hasLowerBound_one_succDiagPMap hr hx, ?_, ?_,
    denseRange_domain_of_le_two isSelfAdjoint_succDiagPMap zero_lt_one
      hasLowerBound_one_succDiagPMap hr hr2.le⟩
  · -- `y_n = (n + 1) ^ (-(r + 3) / 2)` satisfies `y ∈ D(A) \ D(A_r)`.
    set α : ℝ := -((r + 3) / 2)
    let y₀ : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨_, rpow_seq_mem_l2 (γ := α) (by dsimp [α]; linarith)⟩
    have hy_dom : y₀ ∈ succDiagPMap.domain := by
      rw [← leftDefinite_two_domain_eq isSelfAdjoint_succDiagPMap
        (hasLowerBound_one_succDiagPMap.isNonnegative zero_le_one),
        show (2 : ℝ) / 2 = 1 by norm_num, mem_rpow_succDiagPMap_iff]
      exact ((summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow.mpr (by dsimp [α]; linarith))).congr
        fun n ↦ (rpow_seq_term_eq 1 α n).symm
    refine ⟨⟨y₀, hy_dom⟩, fun hmem_Ar ↦ ?_⟩
    rw [mem_leftDefiniteOperator_domain_iff, coe_domainToLeftDefiniteOfLeTwo_apply,
      mem_rpow_succDiagPMap_iff] at hmem_Ar
    have hcongr : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) :=
      hmem_Ar.congr fun n ↦ (rpow_seq_term_eq ((r + 2) / 2) α n).trans
        (by congr 1; dsimp [α]; ring)
    exact (by rw [Real.summable_nat_rpow]; norm_num : ¬ Summable fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ))
      ((summable_nat_add_iff 1).mp hcongr)
  · -- `z_n = (n + 1) ^ (-(r + 4) / 4)` satisfies `z ∈ V_r \ D(A)`.
    set β : ℝ := -((r + 4) / 4)
    let z₀ : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨_, rpow_seq_mem_l2 (γ := β) (by dsimp [β]; linarith)⟩
    have hz_Vr : z₀ ∈ (succDiagPMap.rpow isSelfAdjoint_succDiagPMap
        (hasLowerBound_one_succDiagPMap.isNonnegative zero_le_one) (r / 2)).domain := by
      rw [mem_rpow_succDiagPMap_iff]
      exact ((summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow.mpr (by dsimp [β]; linarith))).congr
        fun n ↦ (rpow_seq_term_eq (r / 2) β n).symm
    refine ⟨⟨⟨z₀, hz_Vr⟩⟩, fun hz_dom ↦ ?_⟩
    rw [LeftDefiniteSpace.coe_mk, ← leftDefinite_two_domain_eq isSelfAdjoint_succDiagPMap
      (hasLowerBound_one_succDiagPMap.isNonnegative zero_le_one),
      show (2 : ℝ) / 2 = 1 by norm_num, mem_rpow_succDiagPMap_iff] at hz_dom
    have hcongr : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(r / 2))) :=
      hz_dom.congr fun n ↦ (rpow_seq_term_eq 1 β n).trans (by congr 1; dsimp [β]; ring)
    exact (by rw [Real.summable_nat_rpow]; linarith :
      ¬ Summable fun n : ℕ ↦ (n : ℝ) ^ (-(r / 2))) ((summable_nat_add_iff 1).mp hcongr)

/-- Concrete specialization at `r = 1 / 2`: `D((succDiagPMap)_{1/2}) ⊊ D(succDiagPMap) ⊊ V_{1/2}`
with `D(succDiagPMap)` dense in `H_{1/2}`. -/
theorem succDiagPMap_one_half_strict_domain_hierarchy :
    let hr : (0 : ℝ) < 1 / 2 := by norm_num
    let hr2 : (1 / 2 : ℝ) < 2 := by norm_num
    let H_half := LeftDefiniteSpace succDiagPMap isSelfAdjoint_succDiagPMap zero_lt_one
      hasLowerBound_one_succDiagPMap (1 / 2) hr
    let A_half := leftDefiniteOperator succDiagPMap isSelfAdjoint_succDiagPMap zero_lt_one
      hasLowerBound_one_succDiagPMap (1 / 2) hr
    (∀ x : H_half, x ∈ A_half.domain → (x : lp (fun _ : ℕ ↦ ℂ) 2) ∈ succDiagPMap.domain) ∧
      (∃ y : succDiagPMap.domain,
        domainToLeftDefiniteOfLeTwo isSelfAdjoint_succDiagPMap zero_lt_one
          hasLowerBound_one_succDiagPMap hr hr2.le y ∉ A_half.domain) ∧
      (∃ z : H_half, (z : lp (fun _ : ℕ ↦ ℂ) 2) ∉ succDiagPMap.domain) ∧
      DenseRange (domainToLeftDefiniteOfLeTwo isSelfAdjoint_succDiagPMap zero_lt_one
        hasLowerBound_one_succDiagPMap hr hr2.le) :=
  succDiagPMap_strict_domain_hierarchy (by norm_num) (by norm_num)

end ConcreteWitness

end PaperLib.LinearPMap

end
