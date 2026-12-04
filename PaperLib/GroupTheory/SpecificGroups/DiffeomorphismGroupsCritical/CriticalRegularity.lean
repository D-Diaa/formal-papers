/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecificGroups.DiffeomorphismGroupsCritical.HolderDiffeomorph
public import PaperLib.GroupTheory.SpecificGroups.DiffeomorphismGroupsCritical.RigidStabilizer
public import TauCeti.Geometry.Diffeomorphism.Action

import PaperLib.GroupTheory.SpecificGroups.DiffeomorphismGroupsCritical.OneManifoldRigidity
import TauCeti.Geometry.Diffeomorphism.Congr
import TauCeti.Topology.MetricSpace.Holder

/-!
# Regularity Spectra and Critical Regularity of Groups

This module develops the unified $C^{k,\alpha}$ homeomorphism filtration
$\mathcal{D}^{k,\alpha}(E) \le \mathrm{Homeo}(E)$, the regularity spectrum
$\mathrm{Spec}_E(G) \subseteq \{0\} \cup [1, \infty)$, and the critical regularity invariant
$\mathrm{CritReg}_E(G) \in \{-\infty\} \cup [0, \infty]$ (`WithBot ℝ≥0∞`) for faithful actions of
an abstract group $G$ on a real normed space $E$. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Homeomorph.contDiffHolderSubgroup`: the unified subgroup
  $\mathcal{D}^{k,\alpha}(E) \le \mathrm{Homeo}(E)$ obtained as the image of
  `Diffeomorph.holderSubgroup E k α hk hα` under `Diffeomorph.toHomeomorphHom`.
- `PaperLib.Diffeomorph.holderSubgroupMulEquiv`: the canonical group isomorphism
  $\mathrm{Diff}^{k,\alpha}(E) \xrightarrow{\sim} \mathcal{D}^{k,\alpha}(E)$.
- `PaperLib.Diffeomorph.regularitySpectrum`: the set $\mathrm{Spec}_E(G)$ of regularities
  $r \in \{0\} \cup [1, \infty)$ at which $G$ embeds into $\mathrm{Homeo}(E)$ ($r = 0$) or
  $\mathrm{Diff}^{\lfloor r \rfloor, r - \lfloor r \rfloor}(E)$ ($r \ge 1$).
- `PaperLib.Diffeomorph.criticalRegularity`: the supremum
  $\mathrm{CritReg}_E(G) = \sup \mathrm{Spec}_E(G)$ in `WithBot ℝ≥0∞`.

## Main results

- `PaperLib.Homeomorph.contDiffHolderSubgroup_def`,
  `PaperLib.Homeomorph.mem_contDiffHolderSubgroup_iff`,
  `PaperLib.Homeomorph.contDiffHolder_of_mem_contDiffHolderSubgroup`,
  `PaperLib.Homeomorph.contDiffHolder_symm_of_mem_contDiffHolderSubgroup`,
  `PaperLib.Homeomorph.toHomeomorph_mem_contDiffHolderSubgroup_iff`,
  `PaperLib.Homeomorph.contDiffHolderSubgroup_succ_zero_le_one`,
  `PaperLib.Homeomorph.contDiffHolderSubgroup_antitone_lex`,
  `PaperLib.Homeomorph.contDiffHolderSubgroup_strictAnti_real`: two-sided $C^{k,\alpha}$
  characterization, projections, bridging inclusion $\mathcal{D}^{k+1,0}(E) \le
  \mathcal{D}^{k,1}(E)$,
  antitone lexicographic filtration, and strict separation on $\mathbb{R}$.
- `PaperLib.Diffeomorph.holderSubgroupMulEquiv_def`,
  `PaperLib.Diffeomorph.holderSubgroupMulEquiv_apply`,
  `PaperLib.Diffeomorph.holderSubgroupMulEquiv_symm_apply`: canonical coercion and inverse
  evaluation formulas for `PaperLib.Diffeomorph.holderSubgroupMulEquiv`.
- Compact-support global Hölder criteria:
  `PaperLib.Diffeomorph.mem_holderSubgroup_iff_exists_holderWith_of_isCompact_closedActionSupport`
  and
`PaperLib.Diffeomorph.exists_holderWith_symm_of_mem_holderSubgroup_of_isCompact_closedActionSupport`
  give the equivalence between local and global $\alpha$-Hölder continuity of $D^k f$ (and
  $D^k(f^{-1})$) for $C^k$ self-diffeomorphisms with compact closed topological action support.
- `PaperLib.Diffeomorph.regularitySpectrum_def`,
  `PaperLib.Diffeomorph.zero_mem_regularitySpectrum_iff`,
  `PaperLib.Diffeomorph.notMem_regularitySpectrum_of_pos_of_lt_one`,
  `PaperLib.Diffeomorph.regularitySpectrum_subset`,
  `PaperLib.Diffeomorph.add_mem_regularitySpectrum_iff`,
  `PaperLib.Diffeomorph.natCast_mem_regularitySpectrum_iff`: structural characterizations of
  $\mathrm{Spec}_E(G)$.
- `PaperLib.Diffeomorph.criticalRegularity_def`,
  `PaperLib.Diffeomorph.criticalRegularity_eq_bot_iff`,
  `PaperLib.Diffeomorph.criticalRegularity_eq_bot_iff_not_exists_injective_homeomorph`,
  `PaperLib.Diffeomorph.mem_regularitySpectrum_of_le`,
  `PaperLib.Diffeomorph.le_criticalRegularity_of_mem`,
  `PaperLib.Diffeomorph.mem_regularitySpectrum_of_lt_criticalRegularity`: bottom
  characterization, interval law, and sub-critical spectrum membership.
- `PaperLib.Diffeomorph.regularitySpectrum_subset_of_injective`,
  `PaperLib.Diffeomorph.criticalRegularity_le_of_injective`,
  `PaperLib.Diffeomorph.regularitySpectrum_congr_group`,
  `PaperLib.Diffeomorph.criticalRegularity_congr_group`,
  `PaperLib.Diffeomorph.regularitySpectrum_congr_continuousLinearEquiv`,
  `PaperLib.Diffeomorph.criticalRegularity_congr_continuousLinearEquiv`: contravariant subgroup
  monotonicity, group isomorphism invariance, and continuous $\mathbb{R}$-linear equivalence
  invariance.
- `PaperLib.Diffeomorph.criticalRegularity_eq_top_iff_regularitySpectrum`,
  `PaperLib.Diffeomorph.criticalRegularity_eq_top_iff_forall_nat`,
  `PaperLib.Diffeomorph.criticalRegularity_eq_top_of_injective_smooth`,
  `PaperLib.Diffeomorph.criticalRegularity_multiplicative_int`,
  `PaperLib.Diffeomorph.criticalRegularity_unitsInt_real`,
  `PaperLib.Diffeomorph.criticalRegularity_kleinFour_real`,
  `PaperLib.Diffeomorph.criticalRegularity_zmod_real`: smooth criteria and sharp evaluations on
  $\mathbb{Z}$, $\mathbb{Z}^\times$, $\mathbb{Z}^\times \times \mathbb{Z}^\times$, and
  $\mathbb{Z}/n\mathbb{Z}$ ($n \ge 3$).
- `PaperLib.Diffeomorph.kopell_rigidity_holderSubgroup_one`: Kopell's rigidity theorem for
  commuting orientation-preserving diffeomorphisms on $\mathbb{R}$ when
  $f \in \mathrm{Diff}_+^{1,1}(\mathbb{R})$ fixes $a$ and has no fixed points in $(a, c]$.

## References

- [É. Ghys, *Groupes d'homéomorphismes du cercle et cohomologie bornée*][ghys87:groupes] (1987),
  Contemporary Mathematics, Vol. 58, Part III, 81–106, doi:10.1090/conm/058.3/893858.
- [J. Margalef-Roig and E. Outerelo Dominguez, *Differential topology*][roigdomingues1992] (1992),
  North-Holland Mathematics Studies 173, ISBN 0-444-88434-3, Zbl 0760.57001.
- [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), 2nd ed. 2013, Springer New York,
  doi:10.1007/978-1-4419-9982-5.
- A. Navas, *Groups of Circle Diffeomorphisms*, Chicago Lectures in Mathematics, University of
  Chicago Press, Chicago, 2011, Ch. 1 & §4.1.
- N. Kopell, *Commuting diffeomorphisms*, in *Global Analysis* (Proc. Sympos. Pure Math.,
  Vol. XIV, Berkeley, Calif., 1968), Amer. Math. Soc., Providence, RI, 1970, pp. 165–184.

## Tags

diffeomorphism group, Holder regularity, regularity spectrum, critical regularity, Kopell rigidity
-/

public section

open Set Filter
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace PaperLib

/-! ### Unified $C^{k,\alpha}$ Homeomorphism Filtration -/

namespace Homeomorph

section ContDiffHolderSubgroup

/-- For $1 \le k$ and $\alpha \le 1$, the unified subgroup $\mathcal{D}^{k,\alpha}(E)$ of
$\mathrm{Homeo}(E)$ defined as the image of `Diffeomorph.holderSubgroup E k α hk hα` under the
forgetful group homomorphism `Diffeomorph.toHomeomorphHom`. -/
noncomputable def contDiffHolderSubgroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α : ℝ≥0) (hk : 1 ≤ k) (hα : α ≤ 1) : Subgroup (E ≃ₜ E) :=
  (Diffeomorph.holderSubgroup E k α hk hα).map
    (_root_.Diffeomorph.toHomeomorphHom (I := 𝓘(ℝ, E)) (n := k))

/-- Explicit definition of `PaperLib.Homeomorph.contDiffHolderSubgroup` as the subgroup image under
`Diffeomorph.toHomeomorphHom`. -/
theorem contDiffHolderSubgroup_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α : ℝ≥0) (hk : 1 ≤ k) (hα : α ≤ 1) :
    contDiffHolderSubgroup E k α hk hα =
      (Diffeomorph.holderSubgroup E k α hk hα).map
        (_root_.Diffeomorph.toHomeomorphHom (I := 𝓘(ℝ, E)) (n := k)) := by
  rfl

section ImplicitSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A self-homeomorphism $h$ of $E$ belongs to
`PaperLib.Homeomorph.contDiffHolderSubgroup E k α hk hα` if and only if both $h$ and $h^{-1}$
are of class $C^{k,\alpha}$. -/
theorem mem_contDiffHolderSubgroup_iff {k : ℕ} {α : ℝ≥0} {hk : 1 ≤ k} {hα : α ≤ 1}
    {h : E ≃ₜ E} :
    h ∈ contDiffHolderSubgroup E k α hk hα ↔
      ContDiffHolder k α h ∧ ContDiffHolder k α h.symm := by
  rw [contDiffHolderSubgroup_def, Subgroup.mem_map]
  constructor
  · rintro ⟨f, hf, hfh⟩
    rw [_root_.Diffeomorph.toHomeomorphHom_apply] at hfh
    subst hfh
    have hf_cdh : ContDiffHolder k α f :=
      Diffeomorph.mem_holderSubgroup_iff_contDiffHolder.mp hf
    exact ⟨hf_cdh, Diffeomorph.contDiffHolder_symm hk hα f hf_cdh⟩
  · rintro ⟨hh, hhs⟩
    let f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
      ⟨h.toEquiv, hh.contDiff.contMDiff, hhs.contDiff.contMDiff⟩
    refine ⟨f, Diffeomorph.mem_holderSubgroup_iff_contDiffHolder.mpr hh, ?_⟩
    rw [_root_.Diffeomorph.toHomeomorphHom_apply]
    ext x
    rfl

/-- If a self-homeomorphism $h$ belongs to `PaperLib.Homeomorph.contDiffHolderSubgroup E k α hk hα`,
then $h$ is of class $C^{k,\alpha}$. -/
theorem contDiffHolder_of_mem_contDiffHolderSubgroup {k : ℕ} {α : ℝ≥0} {hk : 1 ≤ k} {hα : α ≤ 1}
    {h : E ≃ₜ E} (hh : h ∈ contDiffHolderSubgroup E k α hk hα) :
    ContDiffHolder k α h :=
  (mem_contDiffHolderSubgroup_iff.mp hh).1

/-- If a self-homeomorphism $h$ belongs to `PaperLib.Homeomorph.contDiffHolderSubgroup E k α hk hα`,
then $h^{-1}$ is of class $C^{k,\alpha}$. -/
theorem contDiffHolder_symm_of_mem_contDiffHolderSubgroup {k : ℕ} {α : ℝ≥0} {hk : 1 ≤ k}
    {hα : α ≤ 1} {h : E ≃ₜ E} (hh : h ∈ contDiffHolderSubgroup E k α hk hα) :
    ContDiffHolder k α h.symm :=
  (mem_contDiffHolderSubgroup_iff.mp hh).2

/-- Forgetting smoothness sends $f \in \mathrm{Diff}^k(E)$ into
`PaperLib.Homeomorph.contDiffHolderSubgroup E k α hk hα` if and only if
$f \in \mathrm{holderSubgroup}\;E\;k\;\alpha$. -/
theorem toHomeomorph_mem_contDiffHolderSubgroup_iff {k : ℕ} {α : ℝ≥0} {hk : 1 ≤ k} {hα : α ≤ 1}
    {f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E} :
    f.toHomeomorph ∈ contDiffHolderSubgroup E k α hk hα ↔
      f ∈ Diffeomorph.holderSubgroup E k α hk hα := by
  rw [contDiffHolderSubgroup_def, ← _root_.Diffeomorph.toHomeomorphHom_apply]
  exact Subgroup.mem_map_iff_mem _root_.Diffeomorph.toHomeomorphHom_injective

/-- Bridging inclusion $\mathcal{D}^{k+1, 0}(E) \le \mathcal{D}^{k, 1}(E)$ in $\mathrm{Homeo}(E)$
for every $k \ge 1$. -/
theorem contDiffHolderSubgroup_succ_zero_le_one {k : ℕ} (hk : 1 ≤ k) :
    contDiffHolderSubgroup E (k + 1) 0 (by omega) zero_le_one ≤
      contDiffHolderSubgroup E k 1 hk le_rfl := by
  intro h hh
  rw [mem_contDiffHolderSubgroup_iff] at hh ⊢
  exact ⟨PaperLib.ContDiff.contDiffHolder_of_succ hh.1.contDiff le_rfl,
    PaperLib.ContDiff.contDiffHolder_of_succ hh.2.contDiff le_rfl⟩

/-- Antitone lexicographic filtration of `PaperLib.Homeomorph.contDiffHolderSubgroup`: if
$k_1 < k_2$, or $k_1 = k_2$ and $\alpha_1 \le \alpha_2$, then
$\mathcal{D}^{k_2, \alpha_2}(E) \le \mathcal{D}^{k_1, \alpha_1}(E)$. -/
theorem contDiffHolderSubgroup_antitone_lex {k₁ k₂ : ℕ} {α₁ α₂ : ℝ≥0}
    {hk₁ : 1 ≤ k₁} {hk₂ : 1 ≤ k₂} {hα₁ : α₁ ≤ 1} {hα₂ : α₂ ≤ 1}
    (hlex : k₁ < k₂ ∨ (k₁ = k₂ ∧ α₁ ≤ α₂)) :
    contDiffHolderSubgroup E k₂ α₂ hk₂ hα₂ ≤ contDiffHolderSubgroup E k₁ α₁ hk₁ hα₁ := by
  intro h hh
  rw [mem_contDiffHolderSubgroup_iff] at hh ⊢
  rcases hlex with hlt | ⟨rfl, hα⟩
  · have hle : (↑(k₁ + 1) : ℕ∞ω) ≤ (k₂ : ℕ∞ω) := by exact_mod_cast hlt
    exact ⟨PaperLib.ContDiff.contDiffHolder_of_succ (hh.1.contDiff.of_le hle) hα₁,
      PaperLib.ContDiff.contDiffHolder_of_succ (hh.2.contDiff.of_le hle) hα₁⟩
  · exact ⟨hh.1.mono_exponent hα, hh.2.mono_exponent hα⟩

end ImplicitSpace

/-- On $\mathbb{R}$, the unified homeomorphism subgroups
`PaperLib.Homeomorph.contDiffHolderSubgroup ℝ 1 α` form a strictly decreasing filtration for
$0 < \alpha < \beta \le 1$. -/
theorem contDiffHolderSubgroup_strictAnti_real {α β : ℝ≥0} (hα0 : 0 < α) (hαβ : α < β)
    (hβ1 : β ≤ 1) :
    contDiffHolderSubgroup ℝ 1 β le_rfl hβ1 <
      contDiffHolderSubgroup ℝ 1 α le_rfl (hαβ.le.trans hβ1) := by
  refine lt_of_le_not_ge (contDiffHolderSubgroup_antitone_lex (Or.inr ⟨rfl, hαβ.le⟩)) fun hle ↦ ?_
  have hmem : (Diffeomorph.realCuspDiffeomorph α hα0).toHomeomorph ∈
      contDiffHolderSubgroup ℝ 1 α le_rfl (hαβ.le.trans hβ1) :=
    toHomeomorph_mem_contDiffHolderSubgroup_iff.mpr
      (Diffeomorph.realCuspDiffeomorph_mem_holderSubgroup hα0 (hαβ.le.trans hβ1))
  exact Diffeomorph.realCuspDiffeomorph_notMem_holderSubgroup hα0 hβ1 hαβ
    (toHomeomorph_mem_contDiffHolderSubgroup_iff.mp (hle hmem))

end ContDiffHolderSubgroup

end Homeomorph

namespace Diffeomorph

open _root_.Diffeomorph hiding inv_apply one_apply

/-! ### Canonical Isomorphism and Compact-Support Global-Hölder Equivalence -/

section HolderSubgroupIsoAndCompactSupport

/-- Corestriction of `Diffeomorph.toHomeomorphHom` defines a group isomorphism between
`Diffeomorph.holderSubgroup E k α hk hα` and
`PaperLib.Homeomorph.contDiffHolderSubgroup E k α hk hα`. -/
noncomputable def holderSubgroupMulEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α : ℝ≥0) (hk : 1 ≤ k) (hα : α ≤ 1) :
    holderSubgroup E k α hk hα ≃* Homeomorph.contDiffHolderSubgroup E k α hk hα where
  toFun f := ⟨(f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E).toHomeomorph,
    Homeomorph.toHomeomorph_mem_contDiffHolderSubgroup_iff.mpr f.2⟩
  invFun h := ⟨⟨(h : E ≃ₜ E).toEquiv,
      (Homeomorph.mem_contDiffHolderSubgroup_iff.mp h.2).1.contDiff.contMDiff,
      (Homeomorph.mem_contDiffHolderSubgroup_iff.mp h.2).2.contDiff.contMDiff⟩,
    mem_holderSubgroup_iff_contDiffHolder.mpr
      (Homeomorph.mem_contDiffHolderSubgroup_iff.mp h.2).1⟩
  left_inv _ := Subtype.ext (ext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (_root_.Homeomorph.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (_root_.Homeomorph.ext fun _ ↦ rfl)

/-- Explicit unfolding of `PaperLib.Diffeomorph.holderSubgroupMulEquiv` on elements. -/
theorem holderSubgroupMulEquiv_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (α : ℝ≥0) (hk : 1 ≤ k) (hα : α ≤ 1) (f : holderSubgroup E k α hk hα) :
    (holderSubgroupMulEquiv E k α hk hα f : E ≃ₜ E) =
      (f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E).toHomeomorph := by
  rfl

/-- Coercing `PaperLib.Diffeomorph.holderSubgroupMulEquiv E k α hk hα f` to `E ≃ₜ E` yields
`f.toHomeomorph`. -/
@[simp]
theorem holderSubgroupMulEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {α : ℝ≥0} {hk : 1 ≤ k} {hα : α ≤ 1} (f : holderSubgroup E k α hk hα) :
    (holderSubgroupMulEquiv E k α hk hα f : E ≃ₜ E) =
      (f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E).toHomeomorph := by
  rfl

/-- Applying the inverse of `PaperLib.Diffeomorph.holderSubgroupMulEquiv` evaluates pointwise as the
underlying homeomorphism. -/
@[simp]
theorem holderSubgroupMulEquiv_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {α : ℝ≥0} {hk : 1 ≤ k} {hα : α ≤ 1}
    (h : Homeomorph.contDiffHolderSubgroup E k α hk hα) (x : E) :
    ((holderSubgroupMulEquiv E k α hk hα).symm h : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) x =
      (h : E ≃ₜ E) x := by
  rfl

private lemma iteratedFDeriv_id_eq_zero_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (x : E) :
    iteratedFDeriv ℝ k (id : E → E) x = iteratedFDeriv ℝ k (id : E → E) 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hfd : fderiv ℝ (id : E → E) = fun _ : E ↦ ContinuousLinearMap.id ℝ E :=
    funext fun _ ↦ fderiv_fun_id
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply, Function.comp_apply, hfd]
  congr 1
  rcases m with _ | m
  · ext v
    rfl
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    rfl

/-- For $1 \le k$, $\alpha \le 1$, and a $C^k$ self-diffeomorphism $f$ of $E$ with compact closed
topological action support, $f$ belongs to `Diffeomorph.holderSubgroup E k α hk hα` if and only if
its $k$-th iterated Fréchet derivative is globally $\alpha$-Hölder on $E$. -/
theorem mem_holderSubgroup_iff_exists_holderWith_of_isCompact_closedActionSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {α : ℝ≥0}
    {hk : 1 ≤ k} {hα : α ≤ 1} {f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hK : IsCompact (MulAction.closedActionSupport E f)) :
    f ∈ holderSubgroup E k α hk hα ↔
      ∃ C : ℝ≥0, HolderWith C α (iteratedFDeriv ℝ k f) := by
  rw [mem_holderSubgroup_iff]
  refine ⟨fun hf ↦ ?_, fun ⟨C, hC⟩ ↦ PaperLib.HolderWith.isLocallyHolder hC⟩
  refine hf.exists_holderWith_of_eq_const_compl_compact hK
    (c := iteratedFDeriv ℝ k (id : E → E) 0) fun x hx ↦ ?_
  have hev : (f : E → E) =ᶠ[𝓝 x] (id : E → E) := by
    filter_upwards [(MulAction.isClosed_closedActionSupport f).isOpen_compl.mem_nhds hx] with y hy
    simpa only [smul_def, id_eq] using MulAction.apply_eq_self_of_notMem_closedActionSupport hy
  exact (hev.iteratedFDeriv ℝ k).eq_of_nhds.trans (iteratedFDeriv_id_eq_zero_eval hk x)

/-- If $f \in \mathrm{holderSubgroup}\;E\;k\;\alpha$ has compact closed topological action support,
then the $k$-th iterated Fréchet derivative of $f^{-1}$ is also globally $\alpha$-Hölder on $E$. -/
theorem exists_holderWith_symm_of_mem_holderSubgroup_of_isCompact_closedActionSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {α : ℝ≥0}
    {hk : 1 ≤ k} {hα : α ≤ 1} {f : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hf : f ∈ holderSubgroup E k α hk hα)
    (hK : IsCompact (MulAction.closedActionSupport E f)) :
    ∃ C : ℝ≥0, HolderWith C α (iteratedFDeriv ℝ k f.symm) := by
  have hK_inv : IsCompact (MulAction.closedActionSupport E f⁻¹) := by
    rwa [MulAction.closedActionSupport_inv]
  simpa only [coe_inv] using
    (mem_holderSubgroup_iff_exists_holderWith_of_isCompact_closedActionSupport hK_inv).mp
      ((holderSubgroup E k α hk hα).inv_mem hf)

end HolderSubgroupIsoAndCompactSupport

/-! ### Regularity Spectrum and Critical Regularity -/

section RegularitySpectrumAndCriticalRegularity

/-- The *regularity spectrum* $\mathrm{Spec}_E(G) \subseteq \{0\} \cup [1, \infty)$ of a group $G$
on a real normed space $E$: $r \in \mathrm{Spec}_E(G)$ holds iff either $r = 0$ and $G$ embeds into
$\mathrm{Homeo}(E)$, or $r \ge 1$ and $G$ embeds into
$\mathrm{Diff}^{\lfloor r \rfloor, r - \lfloor r \rfloor}(E)$. -/
def regularitySpectrum (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [Group G] : Set ℝ≥0 :=
  {r : ℝ≥0 |
    (r = 0 ∧ ∃ φ : G →* (E ≃ₜ E), Function.Injective φ) ∨
      ∃ hr : 1 ≤ r,
        ∃ φ : G →* holderSubgroup E ⌊r⌋₊ (r - ⌊r⌋₊)
          (Nat.floor_pos.mpr hr)
          (tsub_le_iff_left.mpr (Nat.lt_floor_add_one r).le),
          Function.Injective φ}

/-- Explicit set-builder unfolding of `PaperLib.Diffeomorph.regularitySpectrum`. -/
theorem regularitySpectrum_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [Group G] :
    regularitySpectrum E G =
      {r : ℝ≥0 |
        (r = 0 ∧ ∃ φ : G →* (E ≃ₜ E), Function.Injective φ) ∨
          ∃ hr : 1 ≤ r,
            ∃ φ : G →* holderSubgroup E ⌊r⌋₊ (r - ⌊r⌋₊)
              (Nat.floor_pos.mpr hr)
              (tsub_le_iff_left.mpr (Nat.lt_floor_add_one r).le),
              Function.Injective φ} := by
  rfl

private lemma exists_injective_holderSubgroup_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Type*} [Group G] {k₁ k₂ : ℕ} {α₁ α₂ : ℝ≥0}
    {hk₁ : 1 ≤ k₁} {hk₂ : 1 ≤ k₂} {hα₁ : α₁ ≤ 1} {hα₂ : α₂ ≤ 1}
    (hk : k₁ = k₂) (hα : α₁ = α₂) :
    (∃ φ : G →* holderSubgroup E k₁ α₁ hk₁ hα₁, Function.Injective φ) ↔
      (∃ φ : G →* holderSubgroup E k₂ α₂ hk₂ hα₂, Function.Injective φ) := by
  subst hk
  subst hα
  rfl

/-- $0$ belongs to `PaperLib.Diffeomorph.regularitySpectrum E G` if and only if $G$ admits an
injective group homomorphism into $\mathrm{Homeo}(E)$. -/
theorem zero_mem_regularitySpectrum_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] :
    0 ∈ regularitySpectrum E G ↔ ∃ φ : G →* (E ≃ₜ E), Function.Injective φ := by
  rw [regularitySpectrum_def, mem_ofPred_eq]
  refine ⟨?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
  rintro (⟨-, h⟩ | ⟨hr, -⟩)
  · exact h
  · exact False.elim (not_le_of_gt zero_lt_one hr)

/-- No regularity $r \in (0, 1)$ belongs to `PaperLib.Diffeomorph.regularitySpectrum E G`. -/
theorem notMem_regularitySpectrum_of_pos_of_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Type*} [Group G] {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1) :
    r ∉ regularitySpectrum E G := by
  rw [regularitySpectrum_def, mem_ofPred_eq]
  rintro (⟨rfl, -⟩ | ⟨hr, -⟩)
  · exact lt_irrefl 0 hr0
  · exact not_le_of_gt hr1 hr

/-- The regularity spectrum `PaperLib.Diffeomorph.regularitySpectrum E G` is contained in
$\{0\} \cup [1, \infty)$. -/
theorem regularitySpectrum_subset (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [Group G] :
    regularitySpectrum E G ⊆ {0} ∪ Set.Ici 1 := by
  intro r hr_mem
  rw [regularitySpectrum_def, mem_ofPred_eq] at hr_mem
  rcases hr_mem with ⟨rfl, -⟩ | ⟨hr, -⟩
  · exact Or.inl rfl
  · exact Or.inr hr

/-- For $1 \le k$ and $\alpha < 1$, $(k : \mathbb{R}_{\ge 0}) + \alpha \in \mathrm{Spec}_E(G)$
if and only if $G$ embeds into `Diffeomorph.holderSubgroup E k α hk hα.le`. -/
theorem add_mem_regularitySpectrum_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] {k : ℕ} {α : ℝ≥0} (hk : 1 ≤ k) (hα : α < 1) :
    (k : ℝ≥0) + α ∈ regularitySpectrum E G ↔
      ∃ φ : G →* holderSubgroup E k α hk hα.le, Function.Injective φ := by
  have hr : (1 : ℝ≥0) ≤ (k : ℝ≥0) + α :=
    (Nat.one_le_cast.mpr hk).trans (le_add_right le_rfl)
  have hfl : ⌊(k : ℝ≥0) + α⌋₊ = k :=
    (Nat.floor_eq_iff zero_le).mpr ⟨le_add_right le_rfl, by gcongr⟩
  have hsub : (k : ℝ≥0) + α - ↑⌊(k : ℝ≥0) + α⌋₊ = α := by
    rw [hfl, add_tsub_cancel_left]
  rw [regularitySpectrum_def, mem_ofPred_eq]
  refine ⟨?_, fun h ↦ Or.inr ⟨hr, (exists_injective_holderSubgroup_congr hfl hsub).mpr h⟩⟩
  rintro (⟨h0, -⟩ | ⟨hr', φ, hφ⟩)
  · exact False.elim ((zero_lt_one.trans_le hr).ne' h0)
  · exact (exists_injective_holderSubgroup_congr hfl hsub).mp ⟨φ, hφ⟩

/-- For an integer $k \ge 1$, $(k : \mathbb{R}_{\ge 0}) \in \mathrm{Spec}_E(G)$ if and only if $G$
admits an injective group homomorphism into $\mathrm{Diff}^k(E)$. -/
theorem natCast_mem_regularitySpectrum_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ≥0) ∈ regularitySpectrum E G ↔
      ∃ φ : G →* (E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E), Function.Injective φ := by
  rw [← add_zero (k : ℝ≥0), add_mem_regularitySpectrum_iff hk zero_lt_one]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨(holderSubgroup E k 0 hk zero_le_one).subtype.comp φ,
      (Subgroup.subtype_injective _).comp hφ⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.codRestrict (holderSubgroup E k 0 hk zero_le_one) fun g ↦ ?_,
      fun a b hab ↦ hψ (congrArg Subtype.val hab)⟩
    rw [holderSubgroup_zero]
    trivial

/-- The *critical regularity* $\mathrm{CritReg}_E(G) := \sup \mathrm{Spec}_E(G)$ of a group $G$ on
a real normed space $E$, valued in `WithBot ℝ≥0∞` ($\{-\infty\} \cup [0, \infty]$). -/
noncomputable def criticalRegularity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [Group G] : WithBot ℝ≥0∞ :=
  ⨆ r ∈ regularitySpectrum E G, ((r : ℝ≥0∞) : WithBot ℝ≥0∞)

/-- Explicit definition of `PaperLib.Diffeomorph.criticalRegularity` as the indexed supremum over
`PaperLib.Diffeomorph.regularitySpectrum E G`. -/
theorem criticalRegularity_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [Group G] :
    criticalRegularity E G =
      ⨆ r ∈ regularitySpectrum E G, ((r : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  rfl

/-- `PaperLib.Diffeomorph.criticalRegularity E G` equals $\bot$ ($-\infty$) if and only if
`PaperLib.Diffeomorph.regularitySpectrum E G` is empty. -/
@[simp]
theorem criticalRegularity_eq_bot_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] :
    criticalRegularity E G = ⊥ ↔ regularitySpectrum E G = ∅ := by
  rw [criticalRegularity_def, iSup_eq_bot, Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun r ↦ ?_
  rw [iSup_eq_bot]
  exact ⟨fun h hr ↦ WithBot.coe_ne_bot (h hr), fun h hr ↦ False.elim (h hr)⟩

/-- **Interval law for `PaperLib.Diffeomorph.regularitySpectrum`**: if $s \in \mathrm{Spec}_E(G)$
and $r \in \{0\} \cup [1, \infty)$ satisfies $r \le s$, then $r \in \mathrm{Spec}_E(G)$. -/
theorem mem_regularitySpectrum_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] {r s : ℝ≥0} (hs : s ∈ regularitySpectrum E G)
    (hr : r = 0 ∨ 1 ≤ r) (hrs : r ≤ s) :
    r ∈ regularitySpectrum E G := by
  rw [regularitySpectrum_def, mem_ofPred_eq] at hs
  rcases hr with rfl | hr1
  · -- Case 1: `r = 0`, forgetting differentiability down to `Homeo(E)`.
    rw [zero_mem_regularitySpectrum_iff]
    rcases hs with ⟨-, φ, hφ⟩ | ⟨hs1, φ, hφ⟩
    · exact ⟨φ, hφ⟩
    · exact ⟨(toHomeomorphHom (I := 𝓘(ℝ, E)) (n := ⌊s⌋₊)).comp
        ((holderSubgroup E ⌊s⌋₊ (s - ⌊s⌋₊) _ _).subtype.comp φ),
        toHomeomorphHom_injective.comp ((Subgroup.subtype_injective _).comp hφ)⟩
  · -- Case 2: `1 ≤ r ≤ s`, transporting along lexicographic inclusion of `contDiffHolderSubgroup`.
    have hs1 : 1 ≤ s := hr1.trans hrs
    rcases hs with ⟨hs0, -⟩ | ⟨hs_ge, φ, hφ⟩
    · exact False.elim ((zero_lt_one.trans_le hs1).ne' hs0)
    · rw [regularitySpectrum_def, mem_ofPred_eq]
      refine Or.inr ⟨hr1, ?_⟩
      have hlex : ⌊r⌋₊ < ⌊s⌋₊ ∨ (⌊r⌋₊ = ⌊s⌋₊ ∧ r - ⌊r⌋₊ ≤ s - ⌊s⌋₊) := by
        rcases lt_or_eq_of_le (Nat.floor_mono hrs) with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, heq ▸ tsub_le_tsub_right hrs _⟩
      have hle := Homeomorph.contDiffHolderSubgroup_antitone_lex (E := E)
        (hk₁ := Nat.floor_pos.mpr hr1) (hk₂ := Nat.floor_pos.mpr hs1)
        (hα₁ := tsub_le_iff_left.mpr (Nat.lt_floor_add_one r).le)
        (hα₂ := tsub_le_iff_left.mpr (Nat.lt_floor_add_one s).le) hlex
      let e₂ := holderSubgroupMulEquiv E ⌊s⌋₊ (s - ⌊s⌋₊)
        (Nat.floor_pos.mpr hs1) (tsub_le_iff_left.mpr (Nat.lt_floor_add_one s).le)
      let e₁ := holderSubgroupMulEquiv E ⌊r⌋₊ (r - ⌊r⌋₊)
        (Nat.floor_pos.mpr hr1) (tsub_le_iff_left.mpr (Nat.lt_floor_add_one r).le)
      refine ⟨e₁.symm.toMonoidHom.comp ((Subgroup.inclusion hle).comp (e₂.toMonoidHom.comp φ)),
        e₁.symm.injective.comp ((Subgroup.inclusion_injective hle).comp (e₂.injective.comp hφ))⟩

/-- `PaperLib.Diffeomorph.criticalRegularity E G` equals $\bot$ ($-\infty$) if and only if $G$
admits no injective group homomorphism into $\mathrm{Homeo}(E)$. -/
theorem criticalRegularity_eq_bot_iff_not_exists_injective_homeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [Group G] :
    criticalRegularity E G = ⊥ ↔ ¬ ∃ φ : G →* (E ≃ₜ E), Function.Injective φ := by
  rw [criticalRegularity_eq_bot_iff, ← zero_mem_regularitySpectrum_iff]
  refine ⟨fun h h0 ↦ by simp [h] at h0, fun h0 ↦ Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_⟩
  exact h0 (mem_regularitySpectrum_of_le hs (Or.inl rfl) zero_le)

/-- Every element of `PaperLib.Diffeomorph.regularitySpectrum E G` is bounded above by
`PaperLib.Diffeomorph.criticalRegularity E G`. -/
theorem le_criticalRegularity_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] {r : ℝ≥0} (hr : r ∈ regularitySpectrum E G) :
    ((r : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ criticalRegularity E G := by
  rw [criticalRegularity_def]
  exact le_biSup (fun s : ℝ≥0 ↦ ((s : ℝ≥0∞) : WithBot ℝ≥0∞)) hr

/-- Every regularity $r \in \{0\} \cup [1, \infty)$ strictly below
`PaperLib.Diffeomorph.criticalRegularity E G` belongs to
`PaperLib.Diffeomorph.regularitySpectrum E G`. -/
theorem mem_regularitySpectrum_of_lt_criticalRegularity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Type*} [Group G] {r : ℝ≥0} (hr : r = 0 ∨ 1 ≤ r)
    (hlt : ((r : ℝ≥0∞) : WithBot ℝ≥0∞) < criticalRegularity E G) :
    r ∈ regularitySpectrum E G := by
  rw [criticalRegularity_def, lt_biSup_iff] at hlt
  obtain ⟨s, hs, hrs⟩ := hlt
  have hrs_le : r ≤ s := (ENNReal.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hrs)).le
  exact mem_regularitySpectrum_of_le hs hr hrs_le

end RegularitySpectrumAndCriticalRegularity

/-! ### Functoriality and Ambient Linear-Equivalence Invariance -/

section FunctorialityAndInvariance

/-- An injective group homomorphism $H \hookrightarrow G$ reverses inclusion on regularity spectra:
$\mathrm{Spec}_E(G) \subseteq \mathrm{Spec}_E(H)$. -/
theorem regularitySpectrum_subset_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G H : Type*} [Group G] [Group H] {φ : H →* G} (hφ : Function.Injective φ) :
    regularitySpectrum E G ⊆ regularitySpectrum E H := by
  intro r hr_mem
  rw [regularitySpectrum_def, mem_ofPred_eq] at hr_mem ⊢
  rcases hr_mem with ⟨rfl, ψ, hψ⟩ | ⟨hr, ψ, hψ⟩
  · exact Or.inl ⟨rfl, ψ.comp φ, hψ.comp hφ⟩
  · exact Or.inr ⟨hr, ψ.comp φ, hψ.comp hφ⟩

/-- An injective group homomorphism $H \hookrightarrow G$ reverses inequality on critical
regularity: $\mathrm{CritReg}_E(G) \le \mathrm{CritReg}_E(H)$. -/
theorem criticalRegularity_le_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G H : Type*} [Group G] [Group H] {φ : H →* G} (hφ : Function.Injective φ) :
    criticalRegularity E G ≤ criticalRegularity E H :=
  biSup_mono (regularitySpectrum_subset_of_injective hφ)

/-- Isomorphic groups have identical regularity spectra on $E$. -/
theorem regularitySpectrum_congr_group {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    regularitySpectrum E G = regularitySpectrum E H :=
  Set.Subset.antisymm
    (regularitySpectrum_subset_of_injective (φ := e.symm.toMonoidHom) e.symm.injective)
    (regularitySpectrum_subset_of_injective (φ := e.toMonoidHom) e.injective)

/-- Isomorphic groups have equal critical regularity on $E$. -/
theorem criticalRegularity_congr_group {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    criticalRegularity E G = criticalRegularity E H := by
  simp only [criticalRegularity_def, regularitySpectrum_congr_group e]

private lemma regularitySpectrum_subset_continuousLinearEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (T : E₁ ≃L[ℝ] E₂)
    {G : Type*} [Group G] :
    regularitySpectrum E₁ G ⊆ regularitySpectrum E₂ G := by
  intro r hr_mem
  rw [regularitySpectrum_def, mem_ofPred_eq] at hr_mem ⊢
  rcases hr_mem with ⟨rfl, φ, hφ⟩ | ⟨hr, φ, hφ⟩
  · exact Or.inl ⟨rfl, (_root_.Homeomorph.homeoCongr T.toHomeomorph).toMonoidHom.comp φ,
      (_root_.Homeomorph.homeoCongr T.toHomeomorph).injective.comp hφ⟩
  · refine Or.inr ⟨hr, ?_⟩
    set k := ⌊r⌋₊
    set α := r - ⌊r⌋₊
    have hk : 1 ≤ k := Nat.floor_pos.mpr hr
    have hα : α ≤ 1 := tsub_le_iff_left.mpr (Nat.lt_floor_add_one r).le
    let e : E₁ ≃ₘ^k⟮𝓘(ℝ, E₁), 𝓘(ℝ, E₂)⟯ E₂ :=
      ⟨T.toEquiv, T.contDiff.contMDiff, T.symm.contDiff.contMDiff⟩
    let ψ₀ : G →* (E₂ ≃ₘ^k⟮𝓘(ℝ, E₂), 𝓘(ℝ, E₂)⟯ E₂) :=
      (diffCongr e).toMonoidHom.comp ((holderSubgroup E₁ k α hk hα).subtype.comp φ)
    have hψ₀_inj : Function.Injective ψ₀ :=
      (diffCongr e).injective.comp ((Subgroup.subtype_injective _).comp hφ)
    refine ⟨ψ₀.codRestrict (holderSubgroup E₂ k α hk hα) fun g ↦ ?_,
      fun a b hab ↦ hψ₀_inj (congrArg Subtype.val hab)⟩
    rw [mem_holderSubgroup_iff_contDiffHolder]
    have hg : ContDiffHolder k α (φ g : E₁ ≃ₘ^k⟮𝓘(ℝ, E₁), 𝓘(ℝ, E₁)⟯ E₁) :=
      mem_holderSubgroup_iff_contDiffHolder.mp (φ g).2
    have hT : ContDiffHolder k α T := PaperLib.ContDiff.contDiffHolder_of_succ T.contDiff hα
    have hTs : ContDiffHolder k α T.symm :=
      PaperLib.ContDiff.contDiffHolder_of_succ T.symm.contDiff hα
    have hcomp : ContDiffHolder k α ((T : E₁ → E₂) ∘ (φ g : E₁ → E₁) ∘ (T.symm : E₂ → E₁)) :=
      hT.comp hk hα (hg.comp hk hα hTs)
    have hcoe : (ψ₀ g : E₂ → E₂) = (T : E₁ → E₂) ∘ (φ g : E₁ → E₁) ∘ (T.symm : E₂ → E₁) := by
      ext x
      exact diffCongr_apply_apply e (φ g) x
    rwa [hcoe]

/-- A continuous $\mathbb{R}$-linear equivalence $T : E_1 \simeq_L E_2$ preserves the regularity
spectrum of every group $G$. -/
theorem regularitySpectrum_congr_continuousLinearEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (T : E₁ ≃L[ℝ] E₂) (G : Type*) [Group G] :
    regularitySpectrum E₁ G = regularitySpectrum E₂ G :=
  Set.Subset.antisymm
    (regularitySpectrum_subset_continuousLinearEquiv T)
    (regularitySpectrum_subset_continuousLinearEquiv T.symm)

/-- A continuous $\mathbb{R}$-linear equivalence $T : E_1 \simeq_L E_2$ preserves the critical
regularity of every group $G$. -/
theorem criticalRegularity_congr_continuousLinearEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (T : E₁ ≃L[ℝ] E₂) (G : Type*) [Group G] :
    criticalRegularity E₁ G = criticalRegularity E₂ G := by
  simp only [criticalRegularity_def, regularitySpectrum_congr_continuousLinearEquiv T G]

end FunctorialityAndInvariance

/-! ### Smooth Criterion and Sharp Evaluations on Cyclic and Finite Groups -/

section SmoothCriterionAndEvaluations

private lemma eq_top_of_forall_nat_le_withBot_ennreal {x : WithBot ℝ≥0∞}
    (h : ∀ m : ℕ, 1 ≤ m → ((m : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ x) : x = ⊤ := by
  cases x with
  | bot =>
    exact False.elim (not_le_of_gt (WithBot.bot_lt_coe ((1 : ℕ) : ℝ≥0∞)) (h 1 le_rfl))
  | coe y =>
    rw [← WithBot.coe_top, WithBot.coe_eq_coe]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    have hm : ((⌊r⌋₊ + 1 : ℕ) : ℝ≥0∞) ≤ y :=
      WithBot.coe_le_coe.mp (h (⌊r⌋₊ + 1) (Nat.le_add_left 1 _))
    have hr : (r : ℝ≥0∞) ≤ ((⌊r⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (Nat.lt_floor_add_one r).le
    exact hr.trans hm

/-- `PaperLib.Diffeomorph.criticalRegularity E G` equals $\top$ ($\infty$) if and only if
$\mathrm{Spec}_E(G) = \{0\} \cup [1, \infty)$. -/
theorem criticalRegularity_eq_top_iff_regularitySpectrum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [Group G] :
    criticalRegularity E G = ⊤ ↔ regularitySpectrum E G = {0} ∪ Set.Ici 1 := by
  constructor
  · intro htop
    refine Set.Subset.antisymm (regularitySpectrum_subset E G) fun r hr ↦ ?_
    have hr' : r = 0 ∨ 1 ≤ r := by simpa only [mem_union, mem_singleton_iff, mem_Ici] using hr
    refine mem_regularitySpectrum_of_lt_criticalRegularity hr' ?_
    rw [htop, ← WithBot.coe_top, WithBot.coe_lt_coe]
    exact ENNReal.coe_lt_top
  · intro hspec
    refine eq_top_of_forall_nat_le_withBot_ennreal fun m hm ↦ ?_
    have hmem : (m : ℝ≥0) ∈ regularitySpectrum E G := by
      rw [hspec]
      exact Or.inr (Nat.one_le_cast.mpr hm)
    simpa only [ENNReal.coe_natCast] using le_criticalRegularity_of_mem hmem

/-- `PaperLib.Diffeomorph.criticalRegularity E G` equals $\top$ ($\infty$) if and only if $G$
embeds into $\mathrm{Diff}^m(E)$ for every integer $m \ge 1$. -/
theorem criticalRegularity_eq_top_iff_forall_nat
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [Group G] :
    criticalRegularity E G = ⊤ ↔
      ∀ m : ℕ, 1 ≤ m → ∃ φ : G →* (E ≃ₘ^m⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E), Function.Injective φ := by
  constructor
  · intro htop m hm
    rw [← natCast_mem_regularitySpectrum_iff hm,
      criticalRegularity_eq_top_iff_regularitySpectrum.mp htop]
    exact Or.inr (Nat.one_le_cast.mpr hm)
  · intro hall
    refine eq_top_of_forall_nat_le_withBot_ennreal fun m hm ↦ ?_
    simpa only [ENNReal.coe_natCast] using
      le_criticalRegularity_of_mem ((natCast_mem_regularitySpectrum_iff hm).mpr (hall m hm))

/-- If $G$ admits an injective group homomorphism into $\mathrm{Diff}^\infty(E)$, then
`PaperLib.Diffeomorph.criticalRegularity E G = ⊤`. -/
theorem criticalRegularity_eq_top_of_injective_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [Group G]
    (h : ∃ φ : G →* (E ≃ₘ[ℝ] E), Function.Injective φ) :
    criticalRegularity E G = ⊤ := by
  obtain ⟨φ, hφ⟩ := h
  refine eq_top_of_forall_nat_le_withBot_ennreal fun m hm ↦ ?_
  have hm_le : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hmem : (m : ℝ≥0) ∈ regularitySpectrum E G :=
    (natCast_mem_regularitySpectrum_iff hm).mpr
      ⟨(castLeHom E hm_le).comp φ, (castLeHom_injective E hm_le).comp hφ⟩
  simpa only [ENNReal.coe_natCast] using le_criticalRegularity_of_mem hmem

private noncomputable def addRightSmoothDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E ≃ₘ[ℝ] E where
  toEquiv := ⟨fun x ↦ x + v, fun x ↦ x - v,
    fun x ↦ add_sub_cancel_right x v, fun x ↦ sub_add_cancel x v⟩
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

/-- On any nontrivial real normed space $E$, the infinite cyclic group $\mathbb{Z}$ has critical
regularity $\top$ ($\infty$). -/
theorem criticalRegularity_multiplicative_int (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    criticalRegularity E (Multiplicative ℤ) = ⊤ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let φ : Multiplicative ℤ →* (E ≃ₘ[ℝ] E) :=
    { toFun := fun n ↦ addRightSmoothDiffeomorph (n.toAdd • v)
      map_one' := by
        ext x
        change x + (0 : ℤ) • v = x
        simp only [zero_zsmul, add_zero]
      map_mul' := fun m n ↦ by
        ext x
        change x + (m.toAdd + n.toAdd) • v = (x + n.toAdd • v) + m.toAdd • v
        rw [add_zsmul]
        abel }
  refine criticalRegularity_eq_top_of_injective_smooth ⟨φ, fun m n hmn ↦ ?_⟩
  have h0 : (m.toAdd : ℝ) • v = (n.toAdd : ℝ) • v := by
    have hev : (0 : E) + m.toAdd • v = 0 + n.toAdd • v := DFunLike.congr_fun hmn 0
    simpa only [zero_add, ← Int.cast_smul_eq_zsmul ℝ] using hev
  exact Multiplicative.toAdd.injective (Int.cast_injective (smul_left_injective ℝ hv h0))

/-- The two-element group $\mathbb{Z}^\times = \{\pm 1\}$ has critical regularity $\top$ ($\infty$)
on $\mathbb{R}$. -/
theorem criticalRegularity_unitsInt_real :
    criticalRegularity ℝ ℤˣ = ⊤ :=
  criticalRegularity_eq_top_of_injective_smooth
    ⟨Homeomorph.unitsIntSmoothHomReal,
      Homeomorph.unitsIntSmoothHomReal_injective⟩

/-- The Klein four-group $\mathbb{Z}^\times \times \mathbb{Z}^\times$ has critical regularity
$\bot$ ($-\infty$) on $\mathbb{R}$. -/
theorem criticalRegularity_kleinFour_real :
    criticalRegularity ℝ (ℤˣ × ℤˣ) = ⊥ :=
  criticalRegularity_eq_bot_iff_not_exists_injective_homeomorph.mpr
    Homeomorph.not_exists_injective_homeomorph_kleinFour_real

/-- For every integer $n \ge 3$, the cyclic group $\mathbb{Z}/n\mathbb{Z}$ has critical regularity
$\bot$ ($-\infty$) on $\mathbb{R}$. -/
theorem criticalRegularity_zmod_real {n : ℕ} (hn : 3 ≤ n) :
    criticalRegularity ℝ (Multiplicative (ZMod n)) = ⊥ :=
  criticalRegularity_eq_bot_iff_not_exists_injective_homeomorph.mpr
    (Homeomorph.not_exists_injective_homeomorph_zmod_of_three_le hn)

end SmoothCriterionAndEvaluations

/-! ### Kopell Rigidity in $\mathrm{Diff}^{1,1}(\mathbb{R})$ -/

section KopellRigidity

private lemma exists_lipschitzOnWith_deriv_of_mem_holderSubgroup_one
    {f : ℝ ≃ₘ^(1 : ℕ)⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ} (hf : f ∈ holderSubgroup ℝ 1 1 le_rfl le_rfl)
    {a c : ℝ} :
    ∃ L : ℝ≥0, LipschitzOnWith L (deriv f) (Set.Icc a c) := by
  have hf_cdh : ContDiffHolder 1 1 f := mem_holderSubgroup_iff_contDiffHolder.mp hf
  have hfd_hol : IsLocallyHolder 1 (fderiv ℝ f) :=
    (contDiffHolder_zero_iff.mp (contDiffHolder_succ_iff.mp hf_cdh).2).2
  have hderiv_hol : ∀ x ∈ Set.Icc a c,
      ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C 1 (deriv f) (Metric.ball x r) := by
    intro x _
    obtain ⟨r, hr, C, hC⟩ := isLocallyHolder_iff.mp hfd_hol x
    refine ⟨r, hr, C, HolderOnWith.of_dist_le fun u hu v hv ↦ ?_⟩
    have hop := (fderiv ℝ f u - fderiv ℝ f v).le_opNorm (1 : ℝ)
    have hsub : (fderiv ℝ f u - fderiv ℝ f v) 1 = deriv f u - deriv f v := sub_apply _ _ 1
    rw [hsub, norm_one, mul_one, ← dist_eq_norm, ← dist_eq_norm] at hop
    exact hop.trans (hC.dist_le hu hv)
  obtain ⟨δ, hδ, L, -, hL, -⟩ :=
    isCompact_Icc.exists_holderOnWith_thickening_and_norm_le hderiv_hol
  exact ⟨L, holderOnWith_one.mp (hL.mono (Metric.self_subset_thickening hδ _))⟩

private lemma forall_neg_of_forall_ne_zero {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) (hnz : ∀ x ∈ Set.Ioc a c, ψ x ≠ 0)
    (hb : ψ b < 0) :
    ∀ x ∈ Set.Ioc a c, ψ x < 0 := by
  intro x hx
  by_contra hnot
  have hpos : 0 < ψ x := lt_of_le_of_ne (not_lt.mp hnot) (hnz x hx).symm
  rcases le_total b x with hbx | hxb
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hbx hcont.continuousOn ⟨hb.le, hpos.le⟩
    exact hnz z ⟨hab.trans_le hz.1, hz.2.trans hx.2⟩ hz0
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hxb hcont.continuousOn ⟨hb.le, hpos.le⟩
    exact hnz z ⟨hx.1.trans_le hz.1, hz.2.trans hbc⟩ hz0

/-- **Kopell's rigidity theorem in $\mathrm{Diff}^{1,1}(\mathbb{R})$**: let $f$ and $g$ be
commuting orientation-preserving $C^1$ self-diffeomorphisms of $\mathbb{R}$ with
$f \in \mathrm{holderSubgroup}\;\mathbb{R}\;1\;1$. If $a < b \le c$, $f(a) = a$, $f$ has no fixed
points in $(a, c]$, and $g(b) = b$, then $g(x) = x$ for all $x \in [a, c]$. -/
theorem kopell_rigidity_holderSubgroup_one
    {f g : ℝ ≃ₘ^(1 : ℕ)⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ}
    (hf : f ∈ holderSubgroup ℝ 1 1 le_rfl le_rfl)
    (hf_mono : StrictMono f) (hg_mono : StrictMono g) (hcomm : Commute f g)
    {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) (hfa : f a = a)
    (hfix : ∀ x ∈ Set.Ioc a c, f x ≠ x) (hgb : g b = b) :
    ∀ x ∈ Set.Icc a c, g x = x := by
  let g₁ : ℝ ≃ₘ^1⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ := castLeHom ℝ le_rfl g
  have hg_eq : (g₁ : ℝ → ℝ) = g := funext (castLeHom_apply le_rfl g)
  rcases lt_or_gt_of_ne (hfix b ⟨hab, hbc⟩) with hfb_lt | hfb_gt
  · -- Case 1: `f x < x` throughout `(a, c]`; apply Kopell's lemma directly to `f` and `g`.
    have hlt_all : ∀ x ∈ Set.Ioc a c, f x < x := fun x hx ↦
      sub_neg.mp (forall_neg_of_forall_ne_zero (f.continuous.sub continuous_id) hab hbc
        (fun z hz ↦ sub_ne_zero.mpr (hfix z hz)) (sub_neg.mpr hfb_lt) x hx)
    obtain ⟨L, hlip⟩ := exists_lipschitzOnWith_deriv_of_mem_holderSubgroup_one hf
    let f₁ : ℝ ≃ₘ^1⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ := castLeHom ℝ le_rfl f
    have hf_eq : (f₁ : ℝ → ℝ) = f := funext (castLeHom_apply le_rfl f)
    exact hg_eq ▸ kopell_lemma (f := f₁) (g := g₁) hab hbc
      (hf_eq.symm ▸ hf_mono) (hg_eq.symm ▸ hg_mono)
      (fun z _ ↦ by rw [hf_eq, hg_eq]; exact DFunLike.congr_fun hcomm.eq z)
      (hf_eq.symm ▸ hfa) (hf_eq.symm ▸ hlt_all) (hf_eq.symm ▸ hlip) (hg_eq.symm ▸ hgb)
  · -- Case 2: `x < f x` throughout `(a, c]`; apply Kopell's lemma to `f⁻¹` and `g`.
    have hgt_all : ∀ y ∈ Set.Ioc a c, y < f y := fun y hy ↦
      sub_neg.mp (forall_neg_of_forall_ne_zero (continuous_id.sub f.continuous) hab hbc
        (fun z hz ↦ sub_ne_zero.mpr (hfix z hz).symm) (sub_neg.mpr hfb_gt) y hy)
    have hc_lt_fc : c < f c := hgt_all c ⟨hab.trans_le hbc, le_rfl⟩
    have hf_inv_mem : f⁻¹ ∈ holderSubgroup ℝ 1 1 le_rfl le_rfl :=
      (holderSubgroup ℝ 1 1 le_rfl le_rfl).inv_mem hf
    have hf_inv_mono : StrictMono ⇑(f⁻¹) :=
      Homeomorph.mem_orientationPreservingSubgroup_iff.mp
        ((Homeomorph.orientationPreservingSubgroup ℝ).inv_mem (x := f.toHomeomorph)
          (Homeomorph.mem_orientationPreservingSubgroup_iff.mpr hf_mono))
    have hf_inv_a : f⁻¹ a = a :=
      hf_mono.injective (by rw [_root_.Diffeomorph.inv_apply, apply_symm_apply, hfa])
    have hf_inv_lt : ∀ y ∈ Set.Ioc a c, f⁻¹ y < y := by
      intro y hy
      have hfy : f (f⁻¹ y) = y := f.apply_symm_apply y
      have haw : a < f⁻¹ y := hf_mono.lt_iff_lt.mp (by rw [hfa, hfy]; exact hy.1)
      have hwc : f⁻¹ y < c := hf_mono.lt_iff_lt.mp (by rw [hfy]; exact hy.2.trans_lt hc_lt_fc)
      simpa only [hfy] using hgt_all (f⁻¹ y) ⟨haw, hwc.le⟩
    obtain ⟨L, hlip⟩ := exists_lipschitzOnWith_deriv_of_mem_holderSubgroup_one hf_inv_mem
    let fi₁ : ℝ ≃ₘ^1⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ := castLeHom ℝ le_rfl f⁻¹
    have hfi_eq : (fi₁ : ℝ → ℝ) = f⁻¹ := funext (castLeHom_apply le_rfl f⁻¹)
    exact hg_eq ▸ kopell_lemma (f := fi₁) (g := g₁) hab hbc
      (hfi_eq.symm ▸ hf_inv_mono) (hg_eq.symm ▸ hg_mono)
      (fun z _ ↦ by rw [hfi_eq, hg_eq]; exact DFunLike.congr_fun hcomm.inv_left.eq z)
      (hfi_eq.symm ▸ hf_inv_a) (hfi_eq.symm ▸ hf_inv_lt)
      (hfi_eq.symm ▸ hlip) (hg_eq.symm ▸ hgb)

end KopellRigidity

/-! ### Domain-Authentic `[Nontrivial]` Non-Vacuity and Non-Tautology Witnesses -/

section NonVacuityWitnesses

private lemma realCuspDiffeomorph_half_toHomeomorph_ne_one :
    (realCuspDiffeomorph (1 / 2) (by norm_num)).toHomeomorph ≠ 1 := by
  intro h1
  have heval := DFunLike.congr_fun h1 (1 : ℝ)
  simp only [coe_toHomeomorph, realCuspDiffeomorph_apply, abs_one, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat, Real.one_rpow, mul_one,
    _root_.Homeomorph.one_apply] at heval
  norm_num at heval

-- Non-vacuity witness for `PaperLib.Homeomorph.contDiffHolderSubgroup`: the cusp diffeomorphism
-- at exponent `1 / 2` yields a nontrivial self-homeomorphism of `ℝ` belonging to `D^{1, 1/2}(ℝ)`.
example : ∃ h : ℝ ≃ₜ ℝ, Nontrivial (ℝ ≃ₜ ℝ) ∧ h ≠ 1 ∧
    h ∈ Homeomorph.contDiffHolderSubgroup ℝ 1 (1 / 2) le_rfl (by norm_num) := by
  let f := realCuspDiffeomorph (1 / 2) (by norm_num)
  have hne : f.toHomeomorph ≠ 1 := realCuspDiffeomorph_half_toHomeomorph_ne_one
  exact ⟨f.toHomeomorph, ⟨f.toHomeomorph, 1, hne⟩, hne,
    Homeomorph.toHomeomorph_mem_contDiffHolderSubgroup_iff.mpr
      (realCuspDiffeomorph_mem_holderSubgroup (by norm_num) (by norm_num))⟩

-- Non-tautology witness for `PaperLib.Homeomorph.contDiffHolderSubgroup`: the cusp diffeomorphism
-- at exponent `1 / 2` yields a nontrivial self-homeomorphism of `ℝ` outside `D^{1, 1}(ℝ)`.
example : ∃ h : ℝ ≃ₜ ℝ, Nontrivial (ℝ ≃ₜ ℝ) ∧
    h ∉ Homeomorph.contDiffHolderSubgroup ℝ 1 1 le_rfl le_rfl := by
  let f := realCuspDiffeomorph (1 / 2) (by norm_num)
  have hne : f.toHomeomorph ≠ 1 := realCuspDiffeomorph_half_toHomeomorph_ne_one
  exact ⟨f.toHomeomorph, ⟨f.toHomeomorph, 1, hne⟩, fun hmem ↦
    realCuspDiffeomorph_notMem_holderSubgroup (α := 1 / 2) (β := 1)
      (by norm_num) le_rfl (by norm_num)
      (Homeomorph.toHomeomorph_mem_contDiffHolderSubgroup_iff.mp hmem)⟩

-- Non-vacuity and non-tautology witness for `PaperLib.Diffeomorph.regularitySpectrum` on `ℝ`:
-- `1` belongs to `Spec_ℝ(ℤ)` while `1 / 2` does not.
example : (1 : ℝ≥0) ∈ regularitySpectrum ℝ (Multiplicative ℤ) ∧
    (1 / 2 : ℝ≥0) ∉ regularitySpectrum ℝ (Multiplicative ℤ) := by
  refine ⟨?_, notMem_regularitySpectrum_of_pos_of_lt_one (by norm_num) (by norm_num)⟩
  rw [criticalRegularity_eq_top_iff_regularitySpectrum.mp (criticalRegularity_multiplicative_int ℝ)]
  exact Or.inr le_rfl

-- Active non-vacuity and non-tautology witness for `kopell_rigidity_holderSubgroup_one` in
-- `Diff_+^{1,1}(ℝ)` via `halfScaleDiffeomorph` and `sinPerturbDiffeomorph` cast along `castLeHom`.
example : ∃ f g : ℝ ≃ₘ^(1 : ℕ)⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
    f ≠ 1 ∧ f ∈ holderSubgroup ℝ 1 1 le_rfl le_rfl ∧
      g ∈ holderSubgroup ℝ 1 1 le_rfl le_rfl ∧ StrictMono f ∧ StrictMono g ∧
      f 0 = 0 ∧ (∀ x ∈ Set.Ioc (0 : ℝ) 1, f x ≠ x) ∧ g 1 = 1 ∧ g (1 / 2) ≠ 1 / 2 := by
  have h2top : ((1 + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  let ι := castLeHom ℝ (k := (1 : ℕ)) (m := ∞) ((Nat.cast_le.mpr (Nat.le_succ 1)).trans h2top)
  have hι (ψ : ℝ ≃ₘ[ℝ] ℝ) : (⇑(ι ψ) : ℝ → ℝ) = ψ := funext (castLeHom_apply _ ψ)
  refine ⟨ι halfScaleDiffeomorph, ι sinPerturbDiffeomorph, fun h ↦ ?_,
    castLeHom_mem_holderSubgroup le_rfl h2top le_rfl halfScaleDiffeomorph,
    castLeHom_mem_holderSubgroup le_rfl h2top le_rfl sinPerturbDiffeomorph,
    (hι halfScaleDiffeomorph).symm ▸ strictMono_halfScaleDiffeomorph,
    (hι sinPerturbDiffeomorph).symm ▸ strictMono_sinPerturbDiffeomorph,
    by simp only [ι, castLeHom_apply, halfScaleDiffeomorph_apply, zero_div],
    fun x hx ↦ ?_,
    by simp only [ι, castLeHom_apply, sinPerturbDiffeomorph_one],
    by simpa only [ι, castLeHom_apply] using sinPerturbDiffeomorph_one_half_ne⟩
  · have h1 := DFunLike.congr_fun h (1 : ℝ)
    simp only [ι, castLeHom_apply, halfScaleDiffeomorph_apply,
      _root_.Diffeomorph.one_apply] at h1
    norm_num at h1
  · simp only [ι, castLeHom_apply, halfScaleDiffeomorph_apply]
    linarith [hx.1]

end NonVacuityWitnesses

end Diffeomorph

end PaperLib
