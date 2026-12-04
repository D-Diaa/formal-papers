module

public import PaperLib.Geometry.Euclidean.Bieberbach.Theorem
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Algebra.Group.Subgroup

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Closed Translation Subgroups, Non-Closed Sharpness Counterexample, and Crystallographic Witnesses

This module proves the structure theorem for closed subgroups of $\mathrm{Transl}(\mathbb{R}^k)$,
establishes sharpness of the closedness hypothesis via the non-closed rational translation subgroup
$\mathbb{Q} \subset \mathbb{R}$, and supplies domain-authentic positive and negative
crystallographic witnesses on $\mathbb{R}^1$ and $\mathbb{R}^2$:

* **Closed additive subgroups of $\mathbb{R}^k$**: defines `EuclideanGeometry.maximalRealSubspace`
  as the largest $\mathbb{R}$-subspace inside an additive subgroup $\Lambda \le \mathbb{R}^k$ and
  proves that every closed additive subgroup containing no nonzero real line is discrete
  (`EuclideanGeometry.discreteTopology_of_isClosed_of_maximalRealSubspace_eq_bot`).
* **Structure theorem for closed translation subgroups**: for every closed subgroup
  $A \le \mathrm{Transl}(\mathbb{R}^k)$, there exist $\ell, d \in \mathbb{N}$ with
  $\ell + d \le k$, an orthogonal splitting
  $\Phi \colon \mathbb{R}^k \simeq_{\ell i} \mathbb{R}^\ell \times_{\ell^2} \mathbb{R}^{k - \ell}$,
  and a topological group isomorphism
  $A \simeqₜ* \mathrm{Multiplicative}(\mathbb{R}^\ell) \times \mathrm{Multiplicative}(\mathbb{Z}^d)$
  under which the identity component `Subgroup.connectedComponentOfOne A` coincides precisely with
  the translations in the $\mathbb{R}^\ell$ factor and $A$ preserves the splitting
  (`EuclideanGeometry.closed_translationSubgroup_structure`).
* **Sharpness of closedness**: constructs `EuclideanGeometry.rationalTranslationSubgroup`
  ($\mathbb{Q} \subset \mathbb{R}$ inside `translationSubgroup 1`), proves it is not closed
  (`EuclideanGeometry.not_isClosed_rationalTranslationSubgroup`), and proves that no abstract
  group isomorphism (hence no topological group isomorphism) exists with
  $\mathrm{Multiplicative}(\mathbb{R}^\ell) \times \mathrm{Multiplicative}(\mathbb{Z}^d)$ for any
  $\ell + d \le 1$ (`EuclideanGeometry.rationalTranslationSubgroup_not_mulEquiv`).
* **Positive and negative witnesses on $\mathbb{R}^1$ and $\mathbb{R}^2$**: integer lattice
  translations `EuclideanGeometry.intTranslationSubgroup k`, non-abelian crystallographic groups
  `EuclideanGeometry.negIntCrystallographic k` ($\mathbb{Z}^k \rtimes \{\pm I\}$, giving
  $D_\infty$ on $\mathbb{R}^1$ and $p2$ on $\mathbb{R}^2$), trivial subgroup $\bot$, full
  translation subgroup $\mathrm{Transl}(\mathbb{R}^k)$, $x$-axis lattice
  `EuclideanGeometry.xAxisIntTranslationSubgroup`, and mixed closed translation subgroup
  `EuclideanGeometry.cylinderTranslationSubgroup` ($\mathbb{R} \times \mathbb{Z}$).

## Main declarations

* `EuclideanGeometry.maximalRealSubspace`, `EuclideanGeometry.maximalRealSubspace_def`,
  `EuclideanGeometry.mem_maximalRealSubspace_iff`,
  `EuclideanGeometry.discreteTopology_of_isClosed_of_maximalRealSubspace_eq_bot`,
  `EuclideanGeometry.closed_translationSubgroup_structure`.
* `EuclideanGeometry.rationalTranslationSubgroup`,
  `EuclideanGeometry.rationalTranslationSubgroup_le`,
  `EuclideanGeometry.not_isClosed_rationalTranslationSubgroup`,
  `EuclideanGeometry.rationalTranslationSubgroup_not_mulEquiv`.
* `EuclideanGeometry.intTranslationSubgroup`,
  `EuclideanGeometry.isCrystallographic_intTranslationSubgroup`,
  `EuclideanGeometry.negIntCrystallographic`,
  `EuclideanGeometry.isCrystallographic_negIntCrystallographic`,
  `EuclideanGeometry.not_le_translationSubgroup_negIntCrystallographic`,
  `EuclideanGeometry.not_isCrystallographic_bot`,
  `EuclideanGeometry.not_isCrystallographic_translationSubgroup`,
  `EuclideanGeometry.xAxisIntTranslationSubgroup`,
  `EuclideanGeometry.not_isCrystallographic_xAxisIntTranslationSubgroup`,
  `EuclideanGeometry.cylinderTranslationSubgroup`,
  `EuclideanGeometry.not_isCrystallographic_cylinderTranslationSubgroup`.
-/

@[expose] public section

open scoped InnerProductSpace Topology

namespace EuclideanGeometry

section ClosedAdditiveSubgroups

variable {k : ℕ}

/-- The largest $\mathbb{R}$-linear subspace contained in an additive subgroup
$\Lambda \le \mathbb{R}^k$, consisting of all vectors $v \in \mathbb{R}^k$ whose entire real line
$\mathbb{R} v$ lies in $\Lambda$. -/
def maximalRealSubspace (Λ : AddSubgroup (EuclideanSpace ℝ (Fin k))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin k)) where
  carrier := {v : EuclideanSpace ℝ (Fin k) | ∀ t : ℝ, t • v ∈ Λ}
  zero_mem' t := by simp
  add_mem' {u v} hu hv t := by
    rw [smul_add]
    exact Λ.add_mem (hu t) (hv t)
  smul_mem' c {v} hv t := by
    rw [smul_smul]
    exact hv (t * c)

/-- Definitional unfolding of `EuclideanGeometry.maximalRealSubspace`. -/
theorem maximalRealSubspace_def (Λ : AddSubgroup (EuclideanSpace ℝ (Fin k))) :
    (maximalRealSubspace Λ : Set (EuclideanSpace ℝ (Fin k))) = {v | ∀ t : ℝ, t • v ∈ Λ} := rfl

@[simp, grind =]
theorem mem_maximalRealSubspace_iff {Λ : AddSubgroup (EuclideanSpace ℝ (Fin k))}
    {v : EuclideanSpace ℝ (Fin k)} :
    v ∈ maximalRealSubspace Λ ↔ ∀ t : ℝ, t • v ∈ Λ := Iff.rfl

theorem maximalRealSubspace_le (Λ : AddSubgroup (EuclideanSpace ℝ (Fin k))) :
    (maximalRealSubspace Λ : Set (EuclideanSpace ℝ (Fin k))) ⊆
      (Λ : Set (EuclideanSpace ℝ (Fin k))) :=
  fun v hv ↦ by simpa using hv 1

/-- Every closed additive subgroup $\Lambda \le \mathbb{R}^k$ containing no nonzero real line is
discrete. -/
theorem discreteTopology_of_isClosed_of_maximalRealSubspace_eq_bot
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin k))}
    (hclosed : IsClosed (Λ : Set (EuclideanSpace ℝ (Fin k))))
    (hbot : maximalRealSubspace Λ = ⊥) :
    DiscreteTopology Λ := by
  by_contra hnot_disc
  -- Since `Λ` is not discrete, every ball around `0` contains a nonzero element of `Λ`.
  have hex_seq : ∀ n : ℕ, ∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    by_contra hnone
    push Not at hnone
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hopen : IsOpen ({x : Λ | ‖x.1‖ < 1 / ((n : ℝ) + 1)}) :=
      isOpen_lt continuous_subtype_val.norm continuous_const
    have hsing : ({x : Λ | ‖x.1‖ < 1 / ((n : ℝ) + 1)}) = {0} := by
      ext ⟨x, hx⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff, AddSubgroup.coe_zero]
      constructor
      · intro hlt
        by_contra hne
        linarith [hnone x hx hne]
      · rintro rfl
        simpa using hε
    rw [hsing] at hopen
    exact hnot_disc (discreteTopology_of_isOpen_singleton_zero hopen)
  choose v hv_mem hv_ne hv_norm using hex_seq
  let u : ℕ → EuclideanSpace ℝ (Fin k) := fun n ↦ (‖v n‖)⁻¹ • v n
  have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne n))]
  have hcomp_sphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    isCompact_sphere _ _
  obtain ⟨u₀, hu₀_sphere, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_sphere.tendsto_subseq hu_sphere
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀_sphere
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hu₀_in_V : u₀ ∈ maximalRealSubspace Λ := by
    intro t
    let m : ℕ → ℤ := fun n ↦ ⌊t / ‖v (φ n)‖⌋
    have hseq_mem : ∀ n, (m n) • v (φ n) ∈ Λ := fun n ↦ Λ.zsmul_mem (hv_mem (φ n)) (m n)
    have hseq_tend : Filter.Tendsto (fun n ↦ (m n) • v (φ n)) Filter.atTop (𝓝 (t • u₀)) := by
      have hv_tend : Filter.Tendsto (fun n ↦ ‖v (φ n)‖) Filter.atTop (𝓝 0) := by
        refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hv_norm (φ n)).le) ?_
        exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
      have herr_tend : Filter.Tendsto
          (fun n ↦ (((m n : ℝ) * ‖v (φ n)‖) - t) • u (φ n)) Filter.atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hv_tend
        rw [norm_smul, Real.norm_eq_abs]
        have hu1 : ‖u (φ n)‖ = 1 := by simpa [Metric.mem_sphere] using hu_sphere (φ n)
        rw [hu1, mul_one]
        have hvn_pos : 0 < ‖v (φ n)‖ := norm_pos_iff.mpr (hv_ne (φ n))
        have hfl1 : (m n : ℝ) ≤ t / ‖v (φ n)‖ := Int.floor_le _
        have hfl2 : t / ‖v (φ n)‖ - 1 < (m n : ℝ) := Int.sub_one_lt_floor _
        have hmul1 : (m n : ℝ) * ‖v (φ n)‖ ≤ t := (le_div_iff₀ hvn_pos).mp hfl1
        have hmul2 : t - ‖v (φ n)‖ < (m n : ℝ) * ‖v (φ n)‖ := by
          have h2 := mul_lt_mul_of_pos_right hfl2 hvn_pos
          rw [sub_mul, div_mul_cancel₀ t hvn_pos.ne', one_mul] at h2
          exact h2
        rw [abs_le]
        constructor <;> linarith
      have hterm_eq : ∀ n, (m n) • v (φ n) =
          (((m n : ℝ) * ‖v (φ n)‖) - t) • u (φ n) + t • u (φ n) := fun n ↦ by
        have hvn_ne : ‖v (φ n)‖ ≠ 0 := norm_ne_zero_iff.mpr (hv_ne (φ n))
        rw [← add_smul, sub_add_cancel, ← Int.cast_smul_eq_zsmul ℝ]
        simp only [u, smul_smul]
        congr 1
        field_simp [hvn_ne]
      simp_rw [hterm_eq]
      have h2 : Filter.Tendsto (fun n ↦ t • u (φ n)) Filter.atTop (𝓝 (t • u₀)) :=
        hφ_tend.const_smul t
      simpa using herr_tend.add h2
    exact hclosed.mem_of_tendsto hseq_tend (Filter.Eventually.of_forall hseq_mem)
  rw [hbot, Submodule.mem_bot] at hu₀_in_V
  exact hu₀_ne hu₀_in_V

/-- **Structure theorem for closed translation subgroups** (`Lemma 4.12` /
`\label{lemma-translations}`, repaired with the necessary closedness hypothesis):
for every closed subgroup $A \le \mathrm{Transl}(\mathbb{R}^k)$, there exist $\ell, d \in
\mathbb{N}$ with $\ell + d \le k$, an orthogonal splitting
$\Phi \colon \mathbb{R}^k \simeq_{\ell i} \mathbb{R}^\ell \times_{\ell^2} \mathbb{R}^{k - \ell}$,
and a topological group isomorphism
$\psi \colon A \simeqₜ* \mathrm{Multiplicative}(\mathbb{R}^\ell) \times
\mathrm{Multiplicative}(\mathbb{Z}^d)$ such that:
1. $g \in A^\circ$ (`Subgroup.connectedComponentOfOne A`) if and only if
   $(\Phi(t(g)))_2 = 0$, and every vector $v \in \mathbb{R}^\ell$ is realized by an element of
   $A^\circ$ acting on $\mathbb{R}^\ell \times \mathbb{R}^{k - \ell}$ via $(y, z) \mapsto
   (y + v, z)$;
2. $A$ preserves the splitting: for every $g \in A$ with $\Phi(t(g)) = (v_g, w_g)$, both the
   pure $\mathbb{R}^\ell$-translation by $(v_g, 0)$ (which lies in $A^\circ$) and the pure
   $\mathbb{R}^{k - \ell}$-translation by $(0, w_g)$ lie in $A$;
3. $\psi$ is compatible with $\Phi$ on the first factor and identifies $A^\circ$ with
   $\mathrm{Multiplicative}(\mathbb{R}^\ell) \times \{1\}$. -/
theorem closed_translationSubgroup_structure
    {A : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hA : A ≤ translationSubgroup k)
    (hclosed : IsClosed (A : Set (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)))) :
    ∃ (ℓ d : ℕ) (_ : ℓ + d ≤ k)
      (Φ : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin (k - ℓ))))
      (ψ : A ≃ₜ* (Multiplicative (EuclideanSpace ℝ (Fin ℓ)) × Multiplicative (Fin d → ℤ))),
      (∀ g : A, g ∈ Subgroup.connectedComponentOfOne A ↔ (Φ (eucTrans g.1)).snd = 0) ∧
      (∀ g : A, g ∈ Subgroup.connectedComponentOfOne A ↔ (ψ g).2 = 1) ∧
      (∀ g : A, Multiplicative.toAdd (ψ g).1 = (Φ (eucTrans g.1)).fst) ∧
      (∀ v : EuclideanSpace ℝ (Fin ℓ), ∃ g ∈ Subgroup.connectedComponentOfOne A,
        ∀ x : EuclideanSpace ℝ (Fin k), Φ (g.1 x) = Φ x + WithLp.toLp 2 (v, 0)) ∧
      (∀ g ∈ A,
        (∀ x : EuclideanSpace ℝ (Fin k), Φ (g x) = Φ x + Φ (eucTrans g)) ∧
        IsometryEquiv.addRight (Φ.symm (WithLp.toLp 2 ((Φ (eucTrans g)).fst, 0))) ∈ A ∧
        IsometryEquiv.addRight (Φ.symm (WithLp.toLp 2 (0, (Φ (eucTrans g)).snd))) ∈ A) := by
  let Λsub : Submodule ℤ (EuclideanSpace ℝ (Fin k)) := translationSubmodule A
  let Λ : AddSubgroup (EuclideanSpace ℝ (Fin k)) := Λsub.toAddSubgroup
  have hcont_addRight :
      Continuous (fun v : EuclideanSpace ℝ (Fin k) ↦ IsometryEquiv.addRight v) := by
    rw [IsometryEquiv.continuous_iff]
    intro x
    exact continuous_const.add continuous_id
  have hΛ_closed : IsClosed (Λ : Set (EuclideanSpace ℝ (Fin k))) :=
    hclosed.preimage hcont_addRight
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := maximalRealSubspace Λ
  let ℓ : ℕ := Module.finrank ℝ V
  have hℓ_le : ℓ ≤ k := by
    calc ℓ = Module.finrank ℝ V := rfl
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.finrank_le V
      _ = k := finrank_euclideanSpace_fin
  have hVperp_dim : Module.finrank ℝ Vᗮ = k - ℓ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  let bV : OrthonormalBasis (Fin ℓ) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (Fintype.equivOfCardEq (by simp [ℓ]))
  let bP : OrthonormalBasis (Fin (k - ℓ)) ℝ Vᗮ :=
    (stdOrthonormalBasis ℝ Vᗮ).reindex (Fintype.equivOfCardEq (by simp [hVperp_dim]))
  -- Orthogonal splitting `Φ : ℝ^k ≃ₗᵢ[ℝ] WithLp 2 (ℝ^ℓ × ℝ^(k - ℓ))`.
  let eProd : WithLp 2 (V × Vᗮ) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin (k - ℓ))) :=
    { toFun := fun p ↦ WithLp.toLp 2 (bV.repr p.fst, bP.repr p.snd)
      invFun := fun q ↦ WithLp.toLp 2 (bV.repr.symm q.fst, bP.repr.symm q.snd)
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective
        exact Prod.ext (bV.repr.symm_apply_apply _) (bP.repr.symm_apply_apply _)
      right_inv := fun q ↦ by
        apply WithLp.ofLp_injective
        exact Prod.ext (bV.repr.apply_symm_apply _) (bP.repr.apply_symm_apply _)
      map_add' := fun p₁ p₂ ↦ by
        apply WithLp.ofLp_injective
        exact Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun c p ↦ by
        apply WithLp.ofLp_injective
        exact Prod.ext (map_smul _ _ _) (map_smul _ _ _)
      norm_map' := fun p ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        simp }
  let Φ : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin (k - ℓ))) :=
    V.orthogonalDecomposition.trans eProd
  have hΦ_fst : ∀ x : EuclideanSpace ℝ (Fin k),
      (Φ x).fst = bV.repr (V.orthogonalProjectionOnto x) := fun x ↦ by
    simp [Φ, eProd]
  have hΦ_snd : ∀ x : EuclideanSpace ℝ (Fin k),
      (Φ x).snd = bP.repr (Vᗮ.orthogonalProjectionOnto x) := fun x ↦ by
    simp [Φ, eProd]
  -- Discrete part `ΛP = Λ ∩ Vᗮ` inside `Vᗮ`, transported to `ℝ^(k - ℓ)` via `bP.repr`.
  let ΛP : Submodule ℤ Vᗮ := Λsub.comap (Vᗮ.subtype.restrictScalars ℤ)
  let ΛP_euc : AddSubgroup (EuclideanSpace ℝ (Fin (k - ℓ))) :=
    ΛP.toAddSubgroup.comap bP.repr.symm.toLinearMap.toAddMonoidHom
  have hΛP_euc_closed : IsClosed (ΛP_euc : Set (EuclideanSpace ℝ (Fin (k - ℓ)))) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (k - ℓ)) ↦
        (bP.repr.symm z : EuclideanSpace ℝ (Fin k))) :=
      continuous_subtype_val.comp bP.repr.symm.continuous
    exact hΛ_closed.preimage hcont
  have hΛP_euc_bot : maximalRealSubspace ΛP_euc = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hvV : (bP.repr.symm z : EuclideanSpace ℝ (Fin k)) ∈ V := by
      intro t
      have ht := hz t
      simpa [ΛP_euc, ΛP, Λ] using ht
    have hvP : (bP.repr.symm z : EuclideanSpace ℝ (Fin k)) ∈ Vᗮ := (bP.repr.symm z).2
    have hv0 : (bP.repr.symm z : EuclideanSpace ℝ (Fin k)) = 0 := by
      have hboth : (bP.repr.symm z : EuclideanSpace ℝ (Fin k)) ∈ V ⊓ Vᗮ := ⟨hvV, hvP⟩
      simpa [Submodule.inf_orthogonal_eq_bot] using hboth
    have hz0 : bP.repr.symm z = 0 := Subtype.ext hv0
    have := congrArg bP.repr hz0
    simpa using this
  have hdisc_euc : DiscreteTopology ΛP_euc :=
    discreteTopology_of_isClosed_of_maximalRealSubspace_eq_bot hΛP_euc_closed hΛP_euc_bot
  let eΛP : ΛP ≃ₜ ΛP_euc :=
    { toFun := fun w ↦ ⟨bP.repr w.1, by simp [ΛP_euc]⟩
      invFun := fun z ↦ ⟨bP.repr.symm z.1, z.2⟩
      left_inv := fun w ↦ Subtype.ext (bP.repr.symm_apply_apply _)
      right_inv := fun z ↦ Subtype.ext (bP.repr.apply_symm_apply _)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact bP.repr.continuous.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact bP.repr.symm.continuous.comp continuous_subtype_val }
  have hdisc_ΛP : DiscreteTopology ΛP := eΛP.discreteTopology_iff.mpr hdisc_euc
  let : DiscreteTopology ΛP := hdisc_ΛP
  let : Module.Finite ℤ ΛP := instModuleFinite_of_discrete_submodule ΛP
  let : Module.Free ℤ ΛP := instModuleFree_of_discrete_submodule ΛP
  let d : ℕ := Module.finrank ℤ ΛP
  have hd_le : d ≤ k - ℓ := by
    have hspan_eq : Submodule.span ℤ (ΛP : Set Vᗮ) = ΛP := Submodule.span_eq ΛP
    have hdisc_span : DiscreteTopology (Submodule.span ℤ (ΛP : Set Vᗮ)) := by
      rw [hspan_eq]; exact hdisc_ΛP
    have hrank_eq := Real.finrank_eq_int_finrank_of_discrete hdisc_span
    have hset_int : Set.finrank ℤ (ΛP : Set Vᗮ) = d := by
      rw [Set.finrank, hspan_eq]
    have hset_real : Set.finrank ℝ (ΛP : Set Vᗮ) ≤ k - ℓ := by
      rw [Set.finrank, ← hVperp_dim]
      exact Submodule.finrank_le _
    omega
  have hℓd_le : ℓ + d ≤ k := by omega
  let bΛ₀ := Module.Free.chooseBasis ℤ ΛP
  have hcardΛ : Fintype.card (Module.Free.ChooseBasisIndex ℤ ΛP) = Fintype.card (Fin d) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Fintype.card_fin]
  let bΛ : Module.Basis (Fin d) ℤ ΛP := bΛ₀.reindex (Fintype.equivOfCardEq hcardΛ)
  -- Helper: decomposition of `eucTrans g` for `g ∈ A`.
  have hg_trans_mem : ∀ g ∈ A, eucTrans g ∈ Λ := fun g hg ↦ by
    obtain ⟨v, hv⟩ := mem_translationSubgroup_iff_exists.mp (hA hg)
    have hveq : eucTrans g = v := by rw [hv, eucTrans_addRight]
    change IsometryEquiv.addRight (eucTrans g) ∈ A
    rwa [hveq, ← hv]
  have horth_sum : ∀ x : EuclideanSpace ℝ (Fin k),
      (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin k)) +
        (Vᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin k)) = x := fun x ↦ by
    simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
      V.starProjection_add_starProjection_orthogonal x
  have hprojP_mem : ∀ g ∈ A, Vᗮ.orthogonalProjectionOnto (eucTrans g) ∈ ΛP := fun g hg ↦ by
    have hsum := horth_sum (eucTrans g)
    have hVmem : (V.orthogonalProjectionOnto (eucTrans g) : EuclideanSpace ℝ (Fin k)) ∈ Λ :=
      maximalRealSubspace_le Λ (V.orthogonalProjectionOnto (eucTrans g)).2
    have hdiff : (Vᗮ.orthogonalProjectionOnto (eucTrans g) : EuclideanSpace ℝ (Fin k)) =
        eucTrans g - (V.orthogonalProjectionOnto (eucTrans g) : EuclideanSpace ℝ (Fin k)) :=
      eq_sub_of_add_eq' hsum
    change (Vᗮ.orthogonalProjectionOnto (eucTrans g) : EuclideanSpace ℝ (Fin k)) ∈ Λsub
    rw [hdiff]
    exact Λ.sub_mem (hg_trans_mem g hg) hVmem
  -- Build `ψ : A ≃ₜ* Multiplicative ℝ^ℓ × Multiplicative (Fin d → ℤ)`.
  let ψ : A ≃ₜ* (Multiplicative (EuclideanSpace ℝ (Fin ℓ)) × Multiplicative (Fin d → ℤ)) :=
    { toFun := fun g ↦
        (Multiplicative.ofAdd (Φ (eucTrans g.1)).fst,
          Multiplicative.ofAdd (bΛ.equivFun ⟨Vᗮ.orthogonalProjectionOnto (eucTrans g.1),
            hprojP_mem g.1 g.2⟩))
      invFun := fun p ↦
        ⟨IsometryEquiv.addRight
          ((bV.repr.symm (Multiplicative.toAdd p.1) : EuclideanSpace ℝ (Fin k)) +
            ((bΛ.equivFun.symm (Multiplicative.toAdd p.2)).1 : EuclideanSpace ℝ (Fin k))), by
          have h1 : (bV.repr.symm (Multiplicative.toAdd p.1) : EuclideanSpace ℝ (Fin k)) ∈ Λ :=
            maximalRealSubspace_le Λ (bV.repr.symm (Multiplicative.toAdd p.1)).2
          have h2 : ((bΛ.equivFun.symm (Multiplicative.toAdd p.2)).1 :
              EuclideanSpace ℝ (Fin k)) ∈ Λ :=
            (bΛ.equivFun.symm (Multiplicative.toAdd p.2)).2
          exact Λ.add_mem h1 h2⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        refine IsometryEquiv.ext fun x ↦ ?_
        have hsum := horth_sum (eucTrans g.1)
        simp only [IsometryEquiv.addRight_apply, toAdd_ofAdd, hΦ_fst, bV.repr.symm_apply_apply,
          LinearEquiv.symm_apply_apply, hsum]
        exact (mem_translationSubgroup_iff_forall.mp (hA g.2) x).symm
      right_inv := fun ⟨u, z⟩ ↦ by
        have hV1 : (bV.repr.symm (Multiplicative.toAdd u) : EuclideanSpace ℝ (Fin k)) ∈ V :=
          (bV.repr.symm (Multiplicative.toAdd u)).2
        have hP2 : ((bΛ.equivFun.symm (Multiplicative.toAdd z)).1 :
            EuclideanSpace ℝ (Fin k)) ∈ Vᗮ :=
          (bΛ.equivFun.symm (Multiplicative.toAdd z)).1.2
        have hprojV : V.orthogonalProjectionOnto
            ((bV.repr.symm (Multiplicative.toAdd u) : EuclideanSpace ℝ (Fin k)) +
              ((bΛ.equivFun.symm (Multiplicative.toAdd z)).1 : EuclideanSpace ℝ (Fin k))) =
            bV.repr.symm (Multiplicative.toAdd u) := by
          rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hP2, add_zero]
        have hprojP : Vᗮ.orthogonalProjectionOnto
            ((bV.repr.symm (Multiplicative.toAdd u) : EuclideanSpace ℝ (Fin k)) +
              ((bΛ.equivFun.symm (Multiplicative.toAdd z)).1 : EuclideanSpace ℝ (Fin k))) =
            (bΛ.equivFun.symm (Multiplicative.toAdd z)).1 := by
          rw [map_add,
            Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
              (V.le_orthogonal_orthogonal hV1),
            zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
        refine Prod.ext ?_ ?_
        · apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, eucTrans_addRight, hΦ_fst, hprojV, bV.repr.apply_symm_apply]
        · apply Multiplicative.toAdd.injective
          change bΛ.equivFun ⟨Vᗮ.orthogonalProjectionOnto
              (eucTrans (IsometryEquiv.addRight
                ((bV.repr.symm (Multiplicative.toAdd u) : EuclideanSpace ℝ (Fin k)) +
                  ((bΛ.equivFun.symm (Multiplicative.toAdd z)).1 : EuclideanSpace ℝ (Fin k))))),
              _⟩ = Multiplicative.toAdd z
          have hsub : (⟨Vᗮ.orthogonalProjectionOnto
              (eucTrans (IsometryEquiv.addRight
                ((bV.repr.symm (Multiplicative.toAdd u) : EuclideanSpace ℝ (Fin k)) +
                  ((bΛ.equivFun.symm (Multiplicative.toAdd z)).1 : EuclideanSpace ℝ (Fin k))))),
              hprojP_mem _ (by
                have h1 : (bV.repr.symm (Multiplicative.toAdd u) : EuclideanSpace ℝ (Fin k)) ∈ Λ :=
                  maximalRealSubspace_le Λ (bV.repr.symm (Multiplicative.toAdd u)).2
                have h2 : ((bΛ.equivFun.symm (Multiplicative.toAdd z)).1 :
                    EuclideanSpace ℝ (Fin k)) ∈ Λ :=
                  (bΛ.equivFun.symm (Multiplicative.toAdd z)).2
                exact Λ.add_mem h1 h2)⟩ : ΛP) =
              bΛ.equivFun.symm (Multiplicative.toAdd z) := by
            apply Subtype.ext
            simpa only [eucTrans_addRight] using hprojP
          rw [hsub, LinearEquiv.apply_symm_apply]
      map_mul' := fun g₁ g₂ ↦ by
        have ht : eucTrans (g₁.1 * g₂.1) = eucTrans g₁.1 + eucTrans g₂.1 := by
          rw [eucTrans_mul, mem_translationSubgroup_iff.mp (hA g₁.2), LinearIsometryEquiv.coe_one,
            id_eq, add_comm]
        refine Prod.ext ?_ ?_
        · apply Multiplicative.toAdd.injective
          change (Φ (eucTrans (g₁.1 * g₂.1))).fst =
            (Φ (eucTrans g₁.1)).fst + (Φ (eucTrans g₂.1)).fst
          rw [ht, map_add, WithLp.add_fst]
        · apply Multiplicative.toAdd.injective
          change bΛ.equivFun ⟨Vᗮ.orthogonalProjectionOnto (eucTrans (g₁.1 * g₂.1)), _⟩ =
            bΛ.equivFun ⟨Vᗮ.orthogonalProjectionOnto (eucTrans g₁.1), _⟩ +
              bΛ.equivFun ⟨Vᗮ.orthogonalProjectionOnto (eucTrans g₂.1), _⟩
          rw [← map_add]
          congr 1
          apply Subtype.ext
          change Vᗮ.orthogonalProjectionOnto (eucTrans (g₁.1 * g₂.1)) =
            Vᗮ.orthogonalProjectionOnto (eucTrans g₁.1) +
              Vᗮ.orthogonalProjectionOnto (eucTrans g₂.1)
          rw [ht, map_add]
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact continuous_ofAdd.comp ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin ℓ))
            (EuclideanSpace ℝ (Fin (k - ℓ)))).continuous.comp
              (Φ.continuous.comp (continuous_eucTrans.comp continuous_subtype_val)))
        · have hcont_sub : Continuous (fun g : A ↦
              (⟨Vᗮ.orthogonalProjectionOnto (eucTrans g.1), hprojP_mem g.1 g.2⟩ : ΛP)) := by
            refine Continuous.subtype_mk ?_ _
            exact Vᗮ.orthogonalProjectionOnto.continuous.comp
              (continuous_eucTrans.comp continuous_subtype_val)
          have hdisc_map : Continuous (fun w : ΛP ↦ Multiplicative.ofAdd (bΛ.equivFun w)) :=
            continuous_of_discreteTopology
          exact hdisc_map.comp hcont_sub
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        rw [IsometryEquiv.continuous_iff]
        intro x
        have h1 : Continuous (fun p : Multiplicative (EuclideanSpace ℝ (Fin ℓ)) ×
            Multiplicative (Fin d → ℤ) ↦
            (bV.repr.symm (Multiplicative.toAdd p.1) : EuclideanSpace ℝ (Fin k))) :=
          continuous_subtype_val.comp (bV.repr.symm.continuous.comp
            (continuous_toAdd.comp continuous_fst))
        have hdisc_z : Continuous (fun z : Multiplicative (Fin d → ℤ) ↦
            ((bΛ.equivFun.symm (Multiplicative.toAdd z)).1 : EuclideanSpace ℝ (Fin k))) :=
          continuous_of_discreteTopology
        have h2 : Continuous (fun p : Multiplicative (EuclideanSpace ℝ (Fin ℓ)) ×
            Multiplicative (Fin d → ℤ) ↦
            ((bΛ.equivFun.symm (Multiplicative.toAdd p.2)).1 : EuclideanSpace ℝ (Fin k))) :=
          hdisc_z.comp continuous_snd
        exact continuous_const.add (h1.add h2) }
  -- Identify `Subgroup.connectedComponentOfOne` in the product target.
  have hcomp_prod : ∀ p : Multiplicative (EuclideanSpace ℝ (Fin ℓ)) × Multiplicative (Fin d → ℤ),
      p ∈ Subgroup.connectedComponentOfOne
        (Multiplicative (EuclideanSpace ℝ (Fin ℓ)) × Multiplicative (Fin d → ℤ)) ↔ p.2 = 1 := by
    intro p
    rw [Subgroup.mem_connectedComponentOfOne_iff,
      show (1 : Multiplicative (EuclideanSpace ℝ (Fin ℓ)) × Multiplicative (Fin d → ℤ)) =
        (1, 1) from rfl, connectedComponent_prod, Set.mem_prod]
    have hconn1 :
        connectedComponent (1 : Multiplicative (EuclideanSpace ℝ (Fin ℓ))) = Set.univ := by
      have hsurj : Function.Surjective
          (Multiplicative.ofAdd : EuclideanSpace ℝ (Fin ℓ) →
            Multiplicative (EuclideanSpace ℝ (Fin ℓ))) :=
        Multiplicative.ofAdd.surjective
      have : PreconnectedSpace (Multiplicative (EuclideanSpace ℝ (Fin ℓ))) :=
        ⟨by rw [← Set.image_univ_of_surjective hsurj]
            exact isPreconnected_univ.image _ continuous_ofAdd.continuousOn⟩
      exact PreconnectedSpace.connectedComponent_eq_univ 1
    have hdisc2 : connectedComponent (1 : Multiplicative (Fin d → ℤ)) = {1} :=
      connectedComponent_eq_singleton 1
    rw [hconn1, hdisc2]
    simp
  have hcomp_psi : ∀ g : A, g ∈ Subgroup.connectedComponentOfOne A ↔ (ψ g).2 = 1 := by
    intro g
    have hmap := ContinuousMulEquiv.map_connectedComponentOfOne ψ
    have hiff : g ∈ Subgroup.connectedComponentOfOne A ↔
        ψ g ∈ Subgroup.connectedComponentOfOne
          (Multiplicative (EuclideanSpace ℝ (Fin ℓ)) × Multiplicative (Fin d → ℤ)) := by
      rw [← hmap, Subgroup.mem_map]
      constructor
      · intro hg; exact ⟨g, hg, rfl⟩
      · rintro ⟨g', hg', heq⟩
        have : g' = g := ψ.injective heq
        exact this ▸ hg'
    exact hiff.trans (hcomp_prod (ψ g))
  have hcomp_snd :
      ∀ g : A, g ∈ Subgroup.connectedComponentOfOne A ↔ (Φ (eucTrans g.1)).snd = 0 := by
    intro g
    rw [hcomp_psi g]
    change Multiplicative.ofAdd
      (bΛ.equivFun ⟨Vᗮ.orthogonalProjectionOnto (eucTrans g.1), hprojP_mem g.1 g.2⟩) = 1 ↔ _
    rw [ofAdd_eq_one, LinearEquiv.map_eq_zero_iff, Subtype.ext_iff, Submodule.coe_zero, hΦ_snd,
      LinearIsometryEquiv.map_eq_zero_iff]
  refine ⟨ℓ, d, hℓd_le, Φ, ψ, hcomp_snd, hcomp_psi, fun g ↦ rfl, ?_, ?_⟩
  · intro v
    let g : A := ψ.symm (Multiplicative.ofAdd v, 1)
    have hg_comp : g ∈ Subgroup.connectedComponentOfOne A := by
      rw [hcomp_psi g]
      simp [g]
    refine ⟨g, hg_comp, fun x ↦ ?_⟩
    have hg_val : g.1 = IsometryEquiv.addRight
        (bV.repr.symm v : EuclideanSpace ℝ (Fin k)) := by
      change IsometryEquiv.addRight
        ((bV.repr.symm v : EuclideanSpace ℝ (Fin k)) +
          ((bΛ.equivFun.symm 0).1 : EuclideanSpace ℝ (Fin k))) = _
      simp
    rw [hg_val, IsometryEquiv.addRight_apply, map_add]
    congr 1
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · change (Φ (bV.repr.symm v : EuclideanSpace ℝ (Fin k))).fst = v
      rw [hΦ_fst, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        bV.repr.apply_symm_apply]
    · change (Φ (bV.repr.symm v : EuclideanSpace ℝ (Fin k))).snd = 0
      rw [hΦ_snd, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (V.le_orthogonal_orthogonal (bV.repr.symm v).2), map_zero]
  · intro g hg
    refine ⟨fun x ↦ ?_, ?_, ?_⟩
    · rw [mem_translationSubgroup_iff_forall.mp (hA hg) x, map_add]
    · have hvec : Φ.symm (WithLp.toLp 2 ((Φ (eucTrans g)).fst, 0)) =
          (V.orthogonalProjectionOnto (eucTrans g) : EuclideanSpace ℝ (Fin k)) := by
        apply Φ.injective
        rw [Φ.apply_symm_apply]
        apply WithLp.ofLp_injective
        refine Prod.ext ?_ ?_
        · change (Φ (eucTrans g)).fst =
            (Φ (V.orthogonalProjectionOnto (eucTrans g) : EuclideanSpace ℝ (Fin k))).fst
          rw [hΦ_fst, hΦ_fst, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
        · change 0 = (Φ (V.orthogonalProjectionOnto (eucTrans g) : EuclideanSpace ℝ (Fin k))).snd
          rw [hΦ_snd, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
            (V.le_orthogonal_orthogonal (V.orthogonalProjectionOnto (eucTrans g)).2), map_zero]
      rw [hvec]
      exact maximalRealSubspace_le Λ (V.orthogonalProjectionOnto (eucTrans g)).2
    · have hvec : Φ.symm (WithLp.toLp 2 (0, (Φ (eucTrans g)).snd)) =
          (Vᗮ.orthogonalProjectionOnto (eucTrans g) : EuclideanSpace ℝ (Fin k)) := by
        apply Φ.injective
        rw [Φ.apply_symm_apply]
        apply WithLp.ofLp_injective
        refine Prod.ext ?_ ?_
        · change 0 = (Φ (Vᗮ.orthogonalProjectionOnto (eucTrans g) : EuclideanSpace ℝ (Fin k))).fst
          rw [hΦ_fst, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
            (Vᗮ.orthogonalProjectionOnto (eucTrans g)).2, map_zero]
        · change (Φ (eucTrans g)).snd =
            (Φ (Vᗮ.orthogonalProjectionOnto (eucTrans g) : EuclideanSpace ℝ (Fin k))).snd
          rw [hΦ_snd, hΦ_snd, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      rw [hvec]
      exact hprojP_mem g hg

end ClosedAdditiveSubgroups

/-! ### Sharpness of closedness: rational translations in `ℝ¹` -/

section NonClosedCounterexample

/-- The non-closed subgroup of rational translations $\mathbb{Q} \subset \mathbb{R}$ inside
`EuclideanGeometry.translationSubgroup 1`. -/
noncomputable def rationalTranslationSubgroup :
    Subgroup (EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1)) where
  carrier := {g | g ∈ translationSubgroup 1 ∧ ∃ q : ℚ, eucTrans g 0 = (q : ℝ)}
  one_mem' := ⟨(translationSubgroup 1).one_mem, 0, by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨(translationSubgroup 1).mul_mem h₁.1 h₂.1, ?_⟩
    obtain ⟨q₁, hq₁⟩ := h₁.2
    obtain ⟨q₂, hq₂⟩ := h₂.2
    refine ⟨q₁ + q₂, ?_⟩
    rw [eucTrans_mul, mem_translationSubgroup_iff.mp h₁.1, LinearIsometryEquiv.coe_one, id_eq]
    simp [hq₁, hq₂, add_comm]
  inv_mem' {g} hg := by
    refine ⟨(translationSubgroup 1).inv_mem hg.1, ?_⟩
    obtain ⟨q, hq⟩ := hg.2
    refine ⟨-q, ?_⟩
    rw [eucTrans_inv, mem_translationSubgroup_iff.mp hg.1, inv_one, LinearIsometryEquiv.coe_one,
      id_eq]
    simp [hq]

/-- Definitional unfolding of `EuclideanGeometry.rationalTranslationSubgroup`. -/
theorem rationalTranslationSubgroup_def :
    (rationalTranslationSubgroup :
      Set (EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1))) =
      {g | g ∈ translationSubgroup 1 ∧ ∃ q : ℚ, eucTrans g 0 = (q : ℝ)} := rfl

@[simp, grind =]
theorem mem_rationalTranslationSubgroup_iff
    {g : EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1)} :
    g ∈ rationalTranslationSubgroup ↔
      g ∈ translationSubgroup 1 ∧ ∃ q : ℚ, eucTrans g 0 = (q : ℝ) := Iff.rfl

theorem rationalTranslationSubgroup_le :
    rationalTranslationSubgroup ≤ translationSubgroup 1 :=
  fun _ hg ↦ hg.1

/-- Explicit group isomorphism between `Multiplicative ℚ` and
`EuclideanGeometry.rationalTranslationSubgroup`. -/
noncomputable def rationalTranslationSubgroupEquiv :
    Multiplicative ℚ ≃* rationalTranslationSubgroup where
  toFun q := ⟨IsometryEquiv.addRight
      (EuclideanSpace.single (0 : Fin 1) ((Multiplicative.toAdd q : ℚ) : ℝ)),
    addRight_mem_translationSubgroup _, Multiplicative.toAdd q, by simp⟩
  invFun g := Multiplicative.ofAdd (Classical.choose g.2.2)
  left_inv q := by
    apply Multiplicative.toAdd.injective
    let gq : rationalTranslationSubgroup :=
      ⟨IsometryEquiv.addRight
          (EuclideanSpace.single (0 : Fin 1) ((Multiplicative.toAdd q : ℚ) : ℝ)),
        addRight_mem_translationSubgroup _, Multiplicative.toAdd q, by simp⟩
    change Classical.choose gq.2.2 = Multiplicative.toAdd q
    have hspec := Classical.choose_spec gq.2.2
    have heval : eucTrans gq.1 0 = ((Multiplicative.toAdd q : ℚ) : ℝ) := by simp [gq]
    have hcast : ((Classical.choose gq.2.2 : ℚ) : ℝ) = ((Multiplicative.toAdd q : ℚ) : ℝ) :=
      hspec.symm.trans heval
    exact Rat.cast_injective hcast
  right_inv g := by
    apply Subtype.ext
    refine IsometryEquiv.ext fun x ↦ ?_
    rw [mem_translationSubgroup_iff_forall.mp g.2.1 x, IsometryEquiv.addRight_apply]
    congr 1
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa [toAdd_ofAdd] using (Classical.choose_spec g.2.2).symm
  map_mul' q₁ q₂ := by
    apply Subtype.ext
    refine IsometryEquiv.ext fun x ↦ ?_
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change (x + EuclideanSpace.single (0 : Fin 1) ((Multiplicative.toAdd (q₁ * q₂) : ℚ) : ℝ)) 0 =
      ((x + EuclideanSpace.single (0 : Fin 1) ((Multiplicative.toAdd q₂ : ℚ) : ℝ)) +
        EuclideanSpace.single (0 : Fin 1) ((Multiplicative.toAdd q₁ : ℚ) : ℝ)) 0
    simp only [toAdd_mul, Rat.cast_add, PiLp.add_apply, PiLp.single_eq_same]
    ring

/-- The subgroup of rational translations in $\mathbb{R}^1$ is NOT closed in
$\mathrm{Isom}(\mathbb{R}^1)$. -/
theorem not_isClosed_rationalTranslationSubgroup :
    ¬ IsClosed (rationalTranslationSubgroup :
      Set (EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1))) := by
  intro hclosed
  let s : ℝ → EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1) :=
    fun r ↦ IsometryEquiv.addRight (EuclideanSpace.single 0 r)
  have hs_cont : Continuous s := by
    rw [IsometryEquiv.continuous_iff]
    intro x
    have hsingle : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
      have : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
          fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext r i; simp [PiLp.single_apply]
      rw [this]
      exact continuous_id.smul continuous_const
    exact continuous_const.add hsingle
  have hpre_closed : IsClosed (s ⁻¹' (rationalTranslationSubgroup : Set _)) :=
    hclosed.preimage hs_cont
  have hpre_eq : s ⁻¹' (rationalTranslationSubgroup : Set _) = Set.range ((↑) : ℚ → ℝ) := by
    ext r
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_rationalTranslationSubgroup_iff,
      Set.mem_range, s, addRight_mem_translationSubgroup, true_and, eucTrans_addRight,
      PiLp.single_apply, ↓reduceIte]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩, fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩⟩
  rw [hpre_eq] at hpre_closed
  have hdense : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have huniv : Set.range ((↑) : ℚ → ℝ) = Set.univ := by
    rw [← hpre_closed.closure_eq, hdense.closure_eq]
  have hmem : Real.sqrt 2 ∈ Set.range ((↑) : ℚ → ℝ) := by rw [huniv]; trivial
  exact irrational_sqrt_two hmem

/-- The non-closed subgroup of rational translations
`EuclideanGeometry.rationalTranslationSubgroup` inside `translationSubgroup 1` is not isomorphic
even as an abstract group to
$\mathrm{Multiplicative}(\mathbb{R}^\ell) \times \mathrm{Multiplicative}(\mathbb{Z}^d)$ for any
$\ell, d \in \mathbb{N}$ with $\ell + d \le 1$, showing that closedness is essential in
`closed_translationSubgroup_structure`. -/
theorem rationalTranslationSubgroup_not_mulEquiv (ℓ d : ℕ) (hℓd : ℓ + d ≤ 1) :
    IsEmpty (rationalTranslationSubgroup ≃*
      (Multiplicative (EuclideanSpace ℝ (Fin ℓ)) × Multiplicative (Fin d → ℤ))) := by
  refine ⟨fun e ↦ ?_⟩
  let eQ : Multiplicative ℚ ≃*
      (Multiplicative (EuclideanSpace ℝ (Fin ℓ)) × Multiplicative (Fin d → ℤ)) :=
    rationalTranslationSubgroupEquiv.trans e
  have hcases : (ℓ = 0 ∧ d = 0) ∨ (ℓ = 1 ∧ d = 0) ∨ (ℓ = 0 ∧ d = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case `ℓ = 0, d = 0`: target is a subsingleton, whereas `ℚ` is nontrivial.
    have hsub : Subsingleton (Multiplicative (EuclideanSpace ℝ (Fin 0)) ×
        Multiplicative (Fin 0 → ℤ)) := inferInstance
    have h01 : (Multiplicative.ofAdd (0 : ℚ)) = Multiplicative.ofAdd (1 : ℚ) :=
      eQ.injective (Subsingleton.elim _ _)
    have : (0 : ℚ) = 1 := Multiplicative.ofAdd.injective h01
    norm_num at this
  · -- Case `ℓ = 1, d = 0`: `ℚ` is countable, whereas `ℝ` is uncountable.
    have hcountQ : Countable (Multiplicative ℚ) := Multiplicative.toAdd.injective.countable
    have hcount_target : Countable
        (Multiplicative (EuclideanSpace ℝ (Fin 1)) × Multiplicative (Fin 0 → ℤ)) :=
      eQ.symm.injective.countable
    have hinjR : Function.Injective
        (fun r : ℝ ↦ (Multiplicative.ofAdd (EuclideanSpace.single (0 : Fin 1) r),
          (1 : Multiplicative (Fin 0 → ℤ)))) := by
      intro r₁ r₂ h
      have h1 : EuclideanSpace.single (0 : Fin 1) r₁ = EuclideanSpace.single (0 : Fin 1) r₂ :=
        Multiplicative.ofAdd.injective (Prod.mk.inj h).1
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h1
    have hcountR : Countable ℝ := hinjR.countable
    exact Cardinal.not_countable_real Set.countable_univ
  · -- Case `ℓ = 0, d = 1`: `ℚ` is `2`-divisible, whereas `ℤ` is not.
    let target1 : Multiplicative (EuclideanSpace ℝ (Fin 0)) × Multiplicative (Fin 1 → ℤ) :=
      (1, Multiplicative.ofAdd (fun _ ↦ (1 : ℤ)))
    let q : ℚ := Multiplicative.toAdd (eQ.symm target1)
    let half : Multiplicative ℚ := Multiplicative.ofAdd (q / 2)
    have hsq : half * half = eQ.symm target1 := by
      apply Multiplicative.toAdd.injective
      simp [half, q]
    have heq : eQ half * eQ half = target1 := by
      rw [← map_mul, hsq, eQ.apply_symm_apply]
    let z : ℤ := (Multiplicative.toAdd (eQ half).2 : Fin 1 → ℤ) 0
    have h2 : z + z = 1 := by
      have hsnd := congrArg (fun p : Multiplicative (EuclideanSpace ℝ (Fin 0)) ×
          Multiplicative (Fin 1 → ℤ) ↦ (Multiplicative.toAdd p.2 : Fin 1 → ℤ) 0) heq
      simpa [target1, z] using hsnd
    omega

end NonClosedCounterexample

/-! ### Positive and negative crystallographic witnesses on `ℝ¹` and `ℝ²` -/

section Witnesses

/-- The standard integer translation lattice $\mathbb{Z}^k \le \mathrm{Transl}(\mathbb{R}^k)$. -/
noncomputable def intTranslationSubgroup (k : ℕ) :
    Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) where
  carrier := {g | g ∈ translationSubgroup k ∧ ∀ i : Fin k, ∃ n : ℤ, eucTrans g i = (n : ℝ)}
  one_mem' := ⟨(translationSubgroup k).one_mem, fun _ ↦ ⟨0, by simp⟩⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨(translationSubgroup k).mul_mem h₁.1 h₂.1, fun i ↦ ?_⟩
    obtain ⟨n₁, hn₁⟩ := h₁.2 i
    obtain ⟨n₂, hn₂⟩ := h₂.2 i
    refine ⟨n₁ + n₂, ?_⟩
    rw [eucTrans_mul, mem_translationSubgroup_iff.mp h₁.1, LinearIsometryEquiv.coe_one, id_eq]
    simp [hn₁, hn₂, add_comm]
  inv_mem' {g} hg := by
    refine ⟨(translationSubgroup k).inv_mem hg.1, fun i ↦ ?_⟩
    obtain ⟨n, hn⟩ := hg.2 i
    refine ⟨-n, ?_⟩
    rw [eucTrans_inv, mem_translationSubgroup_iff.mp hg.1, inv_one, LinearIsometryEquiv.coe_one,
      id_eq]
    simp [hn]

/-- Definitional unfolding of `EuclideanGeometry.intTranslationSubgroup`. -/
theorem intTranslationSubgroup_def (k : ℕ) :
    (intTranslationSubgroup k : Set (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) =
      {g | g ∈ translationSubgroup k ∧ ∀ i : Fin k, ∃ n : ℤ, eucTrans g i = (n : ℝ)} := rfl

@[simp, grind =]
theorem mem_intTranslationSubgroup_iff {k : ℕ}
    {g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)} :
    g ∈ intTranslationSubgroup k ↔
      g ∈ translationSubgroup k ∧ ∀ i : Fin k, ∃ n : ℤ, eucTrans g i = (n : ℝ) := Iff.rfl

/-- For every $k \in \mathbb{N}$ (in particular $k = 1$ and $k = 2$), the standard integer
translation lattice $\mathbb{Z}^k$ is crystallographic. -/
theorem isCrystallographic_intTranslationSubgroup (k : ℕ) :
    IsCrystallographic (intTranslationSubgroup k) := by
  refine ⟨?_, ?_⟩
  · -- Metrical properness: finitely many integer points in any bounded ball.
    intro x R
    let N : ℤ := ⌈max R 0⌉ + 1
    let box : Set (Fin k → ℤ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (-N) N
    have hbox_fin : box.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc (-N) N
    let toInt : intTranslationSubgroup k → (Fin k → ℤ) :=
      fun g i ↦ Classical.choose (g.2.2 i)
    have htoInt_inj : Function.Injective toInt := by
      intro g₁ g₂ h
      apply Subtype.ext
      apply isometryEquiv_ext_eucRot_eucTrans
      · rw [mem_translationSubgroup_iff.mp g₁.2.1, mem_translationSubgroup_iff.mp g₂.2.1]
      · ext i
        rw [Classical.choose_spec (g₁.2.2 i), Classical.choose_spec (g₂.2.2 i)]
        exact congrArg (fun n : ℤ ↦ (n : ℝ)) (congrFun h i)
    have hmaps : toInt '' MulAction.orbitReturnSet (intTranslationSubgroup k) x R ⊆ box := by
      rintro _ ⟨g, hg, rfl⟩ i _
      have hdist : ‖eucTrans g.1‖ ≤ R := by
        have h1 : dist (g.1 x) x ≤ R := hg
        rw [mem_translationSubgroup_iff_forall.mp g.2.1 x, dist_eq_norm, add_sub_cancel_left] at h1
        exact h1
      have hcoord : |eucTrans g.1 i| ≤ R :=
        (PiLp.norm_apply_le (eucTrans g.1) i).trans hdist
      rw [Classical.choose_spec (g.2.2 i)] at hcoord
      have hle_N : (|(toInt g i : ℤ)| : ℝ) ≤ (N : ℝ) := by
        have h1 : (|(toInt g i : ℤ)| : ℝ) ≤ max R 0 := by
          simpa using hcoord.trans (le_max_left R 0)
        have h2 : max R 0 ≤ (⌈max R 0⌉ : ℝ) := Int.le_ceil _
        have h3 : (⌈max R 0⌉ : ℝ) ≤ (N : ℝ) := by
          simp only [N, Int.cast_add, Int.cast_one]; linarith
        linarith
      have hle_int : |toInt g i| ≤ N := by exact_mod_cast hle_N
      exact abs_le.mp hle_int
    exact (hbox_fin.subset hmaps).of_finite_image htoInt_inj.injOn
  · -- Cocompactness: rounding each coordinate to `⌊x i⌋` stays within `√k`.
    refine ⟨Real.sqrt (k : ℝ), Real.sqrt_nonneg _, fun x ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i : Fin k ↦ (⌊x i⌋ : ℝ))
    refine ⟨IsometryEquiv.addRight v, ⟨addRight_mem_translationSubgroup v, fun i ↦ ⟨⌊x i⌋, by
      simp [v]⟩⟩, ?_⟩
    rw [IsometryEquiv.addRight_apply, zero_add, dist_eq_norm]
    have hsq : ‖x - v‖ ^ 2 ≤ (k : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin k, ‖(x - v) i‖ ^ 2
          ≤ ∑ _i : Fin k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 : 0 ≤ x i - (⌊x i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (x i))
            have h2 : x i - (⌊x i⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))
            have hnorm : ‖(x - v) i‖ = x i - (⌊x i⌋ : ℝ) := by
              change |x i - (⌊x i⌋ : ℝ)| = _
              exact abs_of_nonneg h1
            rw [hnorm]
            nlinarith
        _ = (k : ℝ) := by simp
    have hsqrt_sq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    nlinarith [norm_nonneg (x - v), Real.sqrt_nonneg (k : ℝ)]

/-- The non-abelian crystallographic group $\mathbb{Z}^k \rtimes \{\pm I\}$ on $\mathbb{R}^k$
(giving the infinite dihedral group $D_\infty$ on $\mathbb{R}^1$ and the point-reflection
crystallographic group $p2$ on $\mathbb{R}^2$). -/
noncomputable def negIntCrystallographic (k : ℕ) :
    Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) where
  carrier := {g | (eucRot g = 1 ∨ eucRot g = LinearIsometryEquiv.neg ℝ) ∧
    ∀ i : Fin k, ∃ n : ℤ, eucTrans g i = (n : ℝ)}
  one_mem' := ⟨Or.inl eucRot_one, fun _ ↦ ⟨0, by simp⟩⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rcases h₁.1 with h1 | h1 <;> rcases h₂.1 with h2 | h2
      · left; simp [h1, h2]
      · right; simp [h1, h2]
      · right; simp [h1, h2]
      · left
        rw [eucRot_mul, h1, h2]
        refine LinearIsometryEquiv.ext fun x ↦ ?_
        simp
    · obtain ⟨n₁, hn₁⟩ := h₁.2 i
      obtain ⟨n₂, hn₂⟩ := h₂.2 i
      rcases h₁.1 with h1 | h1
      · refine ⟨n₂ + n₁, ?_⟩
        rw [eucTrans_mul, h1, LinearIsometryEquiv.coe_one, id_eq]
        simp [hn₁, hn₂]
      · refine ⟨-n₂ + n₁, ?_⟩
        rw [eucTrans_mul, h1]
        simp [hn₁, hn₂]
  inv_mem' {g} hg := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rcases hg.1 with h1 | h1
      · left; simp [h1]
      · right
        rw [eucRot_inv, h1]
        refine LinearIsometryEquiv.ext fun x ↦ ?_
        simp
    · obtain ⟨n, hn⟩ := hg.2 i
      rcases hg.1 with h1 | h1
      · refine ⟨-n, ?_⟩
        rw [eucTrans_inv, h1, inv_one, LinearIsometryEquiv.coe_one, id_eq]
        simp [hn]
      · refine ⟨n, ?_⟩
        rw [eucTrans_inv, h1]
        have hneg_inv : (LinearIsometryEquiv.neg ℝ :
            EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))⁻¹ =
            LinearIsometryEquiv.neg ℝ := by
          refine LinearIsometryEquiv.ext fun x ↦ ?_; simp
        rw [hneg_inv]
        simp [hn]

/-- Definitional unfolding of `EuclideanGeometry.negIntCrystallographic`. -/
theorem negIntCrystallographic_def (k : ℕ) :
    (negIntCrystallographic k : Set (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) =
      {g | (eucRot g = 1 ∨ eucRot g = LinearIsometryEquiv.neg ℝ) ∧
        ∀ i : Fin k, ∃ n : ℤ, eucTrans g i = (n : ℝ)} := rfl

@[simp, grind =]
theorem mem_negIntCrystallographic_iff {k : ℕ}
    {g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)} :
    g ∈ negIntCrystallographic k ↔
      (eucRot g = 1 ∨ eucRot g = LinearIsometryEquiv.neg ℝ) ∧
      ∀ i : Fin k, ∃ n : ℤ, eucTrans g i = (n : ℝ) := Iff.rfl

/-- For every $k \in \mathbb{N}$, $\mathbb{Z}^k \rtimes \{\pm I\}$ is crystallographic. -/
theorem isCrystallographic_negIntCrystallographic (k : ℕ) :
    IsCrystallographic (negIntCrystallographic k) := by
  have hle : intTranslationSubgroup k ≤ negIntCrystallographic k :=
    fun g hg ↦ ⟨Or.inl hg.1, hg.2⟩
  have hZ := isCrystallographic_intTranslationSubgroup k
  refine ⟨?_, ?_⟩
  · -- Metrical properness: split into `eucRot = 1` and `eucRot = -1` (each finite).
    intro x R
    let negIso : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) :=
      (LinearIsometryEquiv.neg ℝ).toIsometryEquiv
    have hneg_trans : eucTrans negIso = 0 := by rw [eucTrans_def]; simp [negIso]
    have hsub : MulAction.orbitReturnSet (negIntCrystallographic k) x R ⊆
        {g : negIntCrystallographic k | eucRot g.1 = 1 ∧ dist (g.1 x) x ≤ R} ∪
        {g : negIntCrystallographic k |
          eucRot g.1 = LinearIsometryEquiv.neg ℝ ∧ dist (g.1 x) x ≤ R} := by
      intro g hg
      rcases g.2.1 with h1 | h1
      · exact Or.inl ⟨h1, hg⟩
      · exact Or.inr ⟨h1, hg⟩
    refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsub
    · let ι : {g : negIntCrystallographic k | eucRot g.1 = 1 ∧ dist (g.1 x) x ≤ R} →
          MulAction.orbitReturnSet (intTranslationSubgroup k) x R :=
        fun g ↦ ⟨⟨g.1.1, g.2.1, g.1.2.2⟩, g.2.2⟩
      have hfin1 : Finite (MulAction.orbitReturnSet (intTranslationSubgroup k) x R) :=
        (hZ.1 x R).to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_injective ι fun a b hab ↦ by
        ext1; exact Subtype.ext (congrArg (fun z ↦ z.1.1) hab))
    · let R' : ℝ := R + 2 * ‖x‖
      let ι : {g : negIntCrystallographic k |
            eucRot g.1 = LinearIsometryEquiv.neg ℝ ∧ dist (g.1 x) x ≤ R} →
          MulAction.orbitReturnSet (intTranslationSubgroup k) x R' :=
        fun g ↦ ⟨⟨g.1.1 * negIso, ?_, ?_⟩, ?_⟩
      · have hfin2 : Finite (MulAction.orbitReturnSet (intTranslationSubgroup k) x R') :=
          (hZ.1 x R').to_subtype
        exact Set.finite_coe_iff.mp (Finite.of_injective ι fun a b hab ↦ by
          ext1
          apply Subtype.ext
          have hmul : a.1.1 * negIso = b.1.1 * negIso := congrArg (fun z ↦ z.1.1) hab
          exact mul_right_cancel hmul)
      · rw [mem_translationSubgroup_iff, eucRot_mul, g.2.1]
        refine LinearIsometryEquiv.ext fun y ↦ ?_
        simp [negIso]
      · intro i
        obtain ⟨n, hn⟩ := g.1.2.2 i
        refine ⟨n, ?_⟩
        rw [eucTrans_mul, hneg_trans, map_zero, zero_add, hn]
      · rw [MulAction.mem_orbitReturnSet_iff]
        change dist ((g.1.1 * negIso) x) x ≤ R + 2 * ‖x‖
        rw [IsometryEquiv.mul_apply]
        have htri := dist_triangle (g.1.1 (negIso x)) (g.1.1 x) x
        have hd : dist (g.1.1 (negIso x)) (g.1.1 x) = 2 * ‖x‖ := by
          rw [g.1.1.dist_eq, dist_eq_norm]
          have : negIso x - x = (-2 : ℝ) • x := by
            simp [negIso]; module
          rw [this, norm_smul]
          norm_num
        have hgR : dist (g.1.1 x) x ≤ R := g.2.2
        linarith
  · obtain ⟨D, hD, hcov⟩ := hZ.2
    exact ⟨D, hD, fun x ↦ by
      obtain ⟨g, hg, hdist⟩ := hcov x
      exact ⟨g, hle hg, hdist⟩⟩

/-- For every $k \ge 1$ (in particular $k = 1$ and $k = 2$),
`EuclideanGeometry.negIntCrystallographic k` is not contained in
`EuclideanGeometry.translationSubgroup k`. -/
theorem not_le_translationSubgroup_negIntCrystallographic {k : ℕ} (hk : 1 ≤ k) :
    ¬ negIntCrystallographic k ≤ translationSubgroup k := by
  intro hle
  let negIso : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) :=
    (LinearIsometryEquiv.neg ℝ).toIsometryEquiv
  have hneg_trans : eucTrans negIso = 0 := by rw [eucTrans_def]; simp [negIso]
  have hmem : negIso ∈ negIntCrystallographic k :=
    ⟨Or.inr (LinearIsometryEquiv.ext fun y ↦ by simp [negIso]), fun i ↦ ⟨0, by simp [hneg_trans]⟩⟩
  have hrot1 : eucRot negIso = 1 := hle hmem
  let i₀ : Fin k := ⟨0, hk⟩
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i₀ (1 : ℝ)
  have he := congrArg (fun f ↦ (f e) i₀) hrot1
  simp [negIso, e] at he
  norm_num at he

/-- Negative witness (discrete, not cocompact): for $k \ge 1$, the trivial subgroup $\bot$ is not
crystallographic. -/
theorem not_isCrystallographic_bot {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsCrystallographic
      (⊥ : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) := by
  rintro ⟨_, D, hD, hcov⟩
  let i₀ : Fin k := ⟨0, hk⟩
  let x : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i₀ (D + 1)
  obtain ⟨g, hg, hdist⟩ := hcov x
  rw [Subgroup.mem_bot] at hg
  subst hg
  have hnorm : dist x ((1 : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) 0) = D + 1 := by
    change dist x 0 = D + 1
    rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
  linarith

/-- Negative witness (cocompact, not discrete): for $k \ge 1$, the full translation subgroup
`EuclideanGeometry.translationSubgroup k` is not crystallographic. -/
theorem not_isCrystallographic_translationSubgroup {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsCrystallographic (translationSubgroup k) := by
  rintro ⟨hprop, _⟩
  let i₀ : Fin k := ⟨0, hk⟩
  have hfin :
      (MulAction.orbitReturnSet (translationSubgroup k) (0 : EuclideanSpace ℝ (Fin k)) 1).Finite :=
    hprop (0 : EuclideanSpace ℝ (Fin k)) 1
  let f : ℕ → translationSubgroup k := fun n ↦
    ⟨IsometryEquiv.addRight (EuclideanSpace.single i₀ (1 / ((n : ℝ) + 1))),
      addRight_mem_translationSubgroup _⟩
  have hf_mem : ∀ n : ℕ, f n ∈
      MulAction.orbitReturnSet (translationSubgroup k) (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    fun n ↦ by
      rw [MulAction.mem_orbitReturnSet_iff]
      change dist (IsometryEquiv.addRight (EuclideanSpace.single i₀ (1 / ((n : ℝ) + 1))) 0) 0 ≤ 1
      rw [IsometryEquiv.addRight_apply, zero_add, dist_zero_right, PiLp.norm_single,
        Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hf_inj : Function.Injective f := by
    intro m n h
    have h1 : (1 / ((m : ℝ) + 1)) = (1 / ((n : ℝ) + 1)) := by
      have := congrArg (fun g : translationSubgroup k ↦ (eucTrans g.1) i₀) h
      simpa [f] using this
    have h2 : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hm, hn] at h1
      linarith
    exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
  exact Set.infinite_range_of_injective hf_inj (hfin.subset (Set.range_subset_iff.mpr hf_mem))

/-- Negative witness on $\mathbb{R}^2$ (discrete, closed, abelian, infinite, not cocompact):
integer translations along the first coordinate axis $\mathbb{Z} \times \{0\} \le
\mathrm{Transl}(\mathbb{R}^2)$. -/
noncomputable def xAxisIntTranslationSubgroup :
    Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) where
  carrier := {g | g ∈ translationSubgroup 2 ∧ (∃ n : ℤ, eucTrans g 0 = (n : ℝ)) ∧ eucTrans g 1 = 0}
  one_mem' := ⟨(translationSubgroup 2).one_mem, ⟨0, by simp⟩, by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨(translationSubgroup 2).mul_mem h₁.1 h₂.1, ?_, ?_⟩
    · obtain ⟨n₁, hn₁⟩ := h₁.2.1
      obtain ⟨n₂, hn₂⟩ := h₂.2.1
      refine ⟨n₁ + n₂, ?_⟩
      rw [eucTrans_mul, mem_translationSubgroup_iff.mp h₁.1, LinearIsometryEquiv.coe_one, id_eq]
      simp [hn₁, hn₂, add_comm]
    · rw [eucTrans_mul, mem_translationSubgroup_iff.mp h₁.1, LinearIsometryEquiv.coe_one, id_eq]
      simp [h₁.2.2, h₂.2.2]
  inv_mem' {g} hg := by
    refine ⟨(translationSubgroup 2).inv_mem hg.1, ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hg.2.1
      refine ⟨-n, ?_⟩
      rw [eucTrans_inv, mem_translationSubgroup_iff.mp hg.1, inv_one, LinearIsometryEquiv.coe_one,
        id_eq]
      simp [hn]
    · rw [eucTrans_inv, mem_translationSubgroup_iff.mp hg.1, inv_one, LinearIsometryEquiv.coe_one,
        id_eq]
      simp [hg.2.2]

theorem not_isCrystallographic_xAxisIntTranslationSubgroup :
    ¬ IsCrystallographic xAxisIntTranslationSubgroup := by
  rintro ⟨_, D, hD, hcov⟩
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (D + 1)
  obtain ⟨g, hg, hdist⟩ := hcov x
  have h1 : |x 1 - g 0 1| ≤ dist x (g 0) := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x - g 0) 1
  have hg1 : g 0 1 = 0 := hg.2.2
  have hx1 : x 1 = D + 1 := by simp [x]
  rw [hx1, hg1, sub_zero, abs_of_nonneg (by linarith)] at h1
  linarith

/-- Mixed closed translation subgroup $\mathbb{R} \times \mathbb{Z} \le
\mathrm{Transl}(\mathbb{R}^2)$ (cocompact and closed with splitting $\ell = 1, d = 1$, but not
discrete/crystallographic). -/
noncomputable def cylinderTranslationSubgroup :
    Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) where
  carrier := {g | g ∈ translationSubgroup 2 ∧ ∃ n : ℤ, eucTrans g 1 = (n : ℝ)}
  one_mem' := ⟨(translationSubgroup 2).one_mem, 0, by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨(translationSubgroup 2).mul_mem h₁.1 h₂.1, ?_⟩
    obtain ⟨n₁, hn₁⟩ := h₁.2
    obtain ⟨n₂, hn₂⟩ := h₂.2
    refine ⟨n₁ + n₂, ?_⟩
    rw [eucTrans_mul, mem_translationSubgroup_iff.mp h₁.1, LinearIsometryEquiv.coe_one, id_eq]
    simp [hn₁, hn₂, add_comm]
  inv_mem' {g} hg := by
    refine ⟨(translationSubgroup 2).inv_mem hg.1, ?_⟩
    obtain ⟨n, hn⟩ := hg.2
    refine ⟨-n, ?_⟩
    rw [eucTrans_inv, mem_translationSubgroup_iff.mp hg.1, inv_one, LinearIsometryEquiv.coe_one,
      id_eq]
    simp [hn]

theorem not_isCrystallographic_cylinderTranslationSubgroup :
    ¬ IsCrystallographic cylinderTranslationSubgroup := by
  rintro ⟨hprop, _⟩
  have hfin :
      (MulAction.orbitReturnSet cylinderTranslationSubgroup (0 : EuclideanSpace ℝ (Fin 2))
        1).Finite :=
    hprop (0 : EuclideanSpace ℝ (Fin 2)) 1
  let f : ℕ → cylinderTranslationSubgroup := fun n ↦
    ⟨IsometryEquiv.addRight (EuclideanSpace.single (0 : Fin 2) (1 / ((n : ℝ) + 1))),
      addRight_mem_translationSubgroup _, 0, by simp⟩
  have hf_mem : ∀ n : ℕ, f n ∈
      MulAction.orbitReturnSet cylinderTranslationSubgroup (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun n ↦ by
      rw [MulAction.mem_orbitReturnSet_iff]
      change dist (IsometryEquiv.addRight (EuclideanSpace.single (0 : Fin 2) (1 / ((n : ℝ) + 1))) 0)
        0 ≤ 1
      rw [IsometryEquiv.addRight_apply, zero_add, dist_zero_right, PiLp.norm_single,
        Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hf_inj : Function.Injective f := by
    intro m n h
    have h1 : (1 / ((m : ℝ) + 1)) = (1 / ((n : ℝ) + 1)) := by
      have := congrArg (fun g : cylinderTranslationSubgroup ↦ (eucTrans g.1) 0) h
      simpa [f] using this
    have h2 : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hm, hn] at h1
      linarith
    exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
  exact Set.infinite_range_of_injective hf_inj (hfin.subset (Set.range_subset_iff.mpr hf_mem))

end Witnesses

end EuclideanGeometry
