/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.MackeyMeasure

import PaperLib.Topology.LocallyCompactGroupLie.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Compact-Open Stabilizer Density and Double-Coset Hilbert Extensions

This module proves that smooth compactly supported equivariant functions fixed under a compact open
subgroup $V \le T$ are dense in the $V$-fixed Hilbert subspace of $L^2((R \cap T) \backslash T,
\chi|_T)$, and constructs the continuous linear double-coset extension operator
`ContRepresentation.extHat` together with its norm, orthogonality, right-translation,
representative-change, and subgroup-refinement identities.

## Main declarations

* `ContRepresentation.fixedSubmodule`, `ContRepresentation.mkFixedSmooth`: closed $V$-fixed
  subspace of $L^2((R \cap T) \backslash T, \chi|_T)$ and canonical smooth $V$-fixed constructor.
* `ContRepresentation.dense_smoothToFixedSet`, `ContRepresentation.smooth_induction`: finite-coset
  $V$-averaging density and closed-predicate induction on `fixedSubmodule`.
* `ContRepresentation.extHat`, `ContRepresentation.extHat_smooth`,
  `ContRepresentation.norm_sq_extHat`, `ContRepresentation.inner_extHat_eq_zero`: continuous linear
  extension of `extSmooth` to `fixedSubmodule`, with scaled-isometry and pairwise-orthogonality
  identities.
* `ContRepresentation.extHat_rightTranslate`, `ContRepresentation.extHat_changeRep`,
  `ContRepresentation.extHat_refine`: equivariance and refinement compatibility of `extHat`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ComplexConjugate
open scoped ENNReal NNReal Pointwise InnerProductSpace CompactlySupported

namespace ContRepresentation

universe u

/-! ### Orthogonal finite-sum norm helper and dense continuous linear extension -/

section NormAndDenseExtend

/-- Squared norm of a finite sum of pairwise orthogonal vectors in a complex inner product space. -/
theorem norm_sq_finset_sum_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (s : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]; simp_rw [inner_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i (fun j hj hji ↦ by rw [horth i hi j hj hji.symm, map_zero])
    (fun hi' ↦ absurd hi hi'), ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Uniform continuous linear extension of a linear map defined on a dense $\mathbb{C}$-subspace of
a normed space $E$ into a complete normed space $F$. -/
noncomputable def extendCLMOfDenseSet {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {S : Set E} (hd : Dense S) (h0 : (0 : E) ∈ S)
    (hadd : ∀ {a b}, a ∈ S → b ∈ S → a + b ∈ S)
    (hsmul : ∀ (c : ℂ) {a}, a ∈ S → c • a ∈ S)
    (f : S → F) (hf_add : ∀ x y : S, f ⟨x.1 + y.1, hadd x.2 y.2⟩ = f x + f y)
    (hf_smul : ∀ (c : ℂ) (x : S), f ⟨c • x.1, hsmul c x.2⟩ = c • f x)
    {C : ℝ} (hbd : ∀ x : S, ‖f x‖ ≤ C * ‖x.1‖) : E →L[ℂ] F :=
  have hui : IsUniformInducing (Subtype.val : S → E) :=
      isUniformEmbedding_subtype_val.isUniformInducing
  have hdr : DenseRange (Subtype.val : S → E) := by rwa [DenseRange, Subtype.range_coe]
  have hdi : IsDenseInducing (Subtype.val : S → E) := hui.isDenseInducing hdr
  have huc : UniformContinuous f :=
    Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
      let B : ℝ := max C 1
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      refine ⟨ε / B, div_pos hε hB_pos, fun {x y} hxy ↦ ?_⟩
      rw [dist_eq_norm]
      have hneg : -y.1 ∈ S := by simpa using hsmul (-1) y.2
      have hsub_mem : x.1 - y.1 ∈ S := by simpa [sub_eq_add_neg] using hadd x.2 hneg
      have hf_neg : f ⟨-y.1, hneg⟩ = -f y := eq_neg_of_add_eq_zero_left <| by
        rw [← hf_add ⟨-y.1, hneg⟩ y]; convert (by simpa using hf_smul 0 ⟨0, h0⟩ : f ⟨0, h0⟩ = 0)
        exact neg_add_cancel y.1
      rw [show f x - f y = f ⟨x.1 - y.1, hsub_mem⟩ by
        rw [sub_eq_add_neg, ← hf_neg, ← hf_add];
        exact congrArg f (Subtype.ext (sub_eq_add_neg _ _).symm)]
      calc ‖f ⟨x.1 - y.1, hsub_mem⟩‖ ≤ C * ‖x.1 - y.1‖ := hbd _
        _ ≤ B * ‖x.1 - y.1‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)
        _ < B * (ε / B) := by
          refine mul_lt_mul_of_pos_left ?_ hB_pos
          rwa [Subtype.dist_eq, dist_eq_norm] at hxy
        _ = ε := mul_div_cancel₀ ε hB_pos.ne'
  have hcont : Continuous (hdi.extend f) :=
    (uniformContinuous_uniformly_extend hui hdr huc).continuous
  have heq : ∀ x : S, hdi.extend f x.1 = f x := fun x ↦ hdi.extend_eq huc.continuous x
  { toFun := hdi.extend f
    map_add' := fun a b ↦ by
      refine hdi.dense.induction_on a (isClosed_eq (hcont.comp (continuous_add_const b))
        (hcont.add continuous_const)) fun x ↦ ?_
      refine hdi.dense.induction_on b (isClosed_eq (hcont.comp (continuous_const_add x.1))
        (continuous_const.add hcont)) fun y ↦ ?_
      change hdi.extend f (⟨x.1 + y.1, hadd x.2 y.2⟩ : S).1 =
        hdi.extend f x.1 + hdi.extend f y.1
      rw [heq, heq, heq, hf_add]
    map_smul' := fun c a ↦ by
      rw [RingHom.id_apply]
      refine hdi.dense.induction_on a
        (isClosed_eq (hcont.comp (continuous_const_smul c))
          ((continuous_const_smul c).comp hcont))
        fun x ↦ ?_
      change hdi.extend f (⟨c • x.1, hsmul c x.2⟩ : S).1 = c • hdi.extend f x.1
      rw [heq, heq, hf_smul]
    cont := hcont }

/-- `extendCLMOfDenseSet` agrees with the given map on the dense subset $S$. -/
@[simp, grind =]
theorem extendCLMOfDenseSet_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {S : Set E} (hd : Dense S) (h0 : (0 : E) ∈ S)
    (hadd : ∀ {a b}, a ∈ S → b ∈ S → a + b ∈ S)
    (hsmul : ∀ (c : ℂ) {a}, a ∈ S → c • a ∈ S)
    (f : S → F) (hf_add : ∀ x y : S, f ⟨x.1 + y.1, hadd x.2 y.2⟩ = f x + f y)
    (hf_smul : ∀ (c : ℂ) (x : S), f ⟨c • x.1, hsmul c x.2⟩ = c • f x)
    {C : ℝ} (hbd : ∀ x : S, ‖f x‖ ≤ C * ‖x.1‖) (x : S) :
    extendCLMOfDenseSet hd h0 hadd hsmul f hf_add hf_smul hbd x.1 = f x := by
  let hui : IsUniformInducing (Subtype.val : S → E) :=
      isUniformEmbedding_subtype_val.isUniformInducing
  have hdr : DenseRange (Subtype.val : S → E) := by rwa [DenseRange, Subtype.range_coe]
  let hdi : IsDenseInducing (Subtype.val : S → E) := hui.isDenseInducing hdr
  have huc : UniformContinuous f := by
    refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_
    let B : ℝ := max C 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    refine ⟨ε / B, div_pos hε hB_pos, fun {a b} hab ↦ ?_⟩
    rw [dist_eq_norm]
    have hneg : -b.1 ∈ S := by simpa using hsmul (-1) b.2
    have hsub_mem : a.1 - b.1 ∈ S := by simpa [sub_eq_add_neg] using hadd a.2 hneg
    have hf0 : f ⟨0, h0⟩ = 0 := by have h := hf_smul 0 ⟨0, h0⟩; simpa using h
    have hf_neg : f ⟨-b.1, hneg⟩ = -f b := by
      apply eq_neg_of_add_eq_zero_left
      rw [← hf_add ⟨-b.1, hneg⟩ b]; convert hf0; exact neg_add_cancel b.1
    have hf_sub : f a - f b = f ⟨a.1 - b.1, hsub_mem⟩ := by
      rw [sub_eq_add_neg, ← hf_neg, ← hf_add]
      congr 1; exact Subtype.ext (sub_eq_add_neg a.1 b.1).symm
    rw [hf_sub]
    calc ‖f ⟨a.1 - b.1, hsub_mem⟩‖ ≤ C * ‖a.1 - b.1‖ := hbd _
      _ ≤ B * ‖a.1 - b.1‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)
      _ < B * (ε / B) := by
        refine mul_lt_mul_of_pos_left ?_ hB_pos
        rwa [Subtype.dist_eq, dist_eq_norm] at hab
      _ = ε := mul_div_cancel₀ ε hB_pos.ne'
  exact hdi.extend_eq huc.continuous x

end NormAndDenseExtend

/-! ### Compact-open $V$-averaging density and `extHat` on $L^2((R \cap T) \backslash T,
  \chi|_T)^V$ -/

section SingleStage

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T R : Subgroup G} (hRT : R ≤ T) {χ : R →* ℂ}
  (hχT : IsUnitaryChar (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
  [T2Space (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))]
  [MeasurableSpace (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))]
  [BorelSpace (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))]
  {νT : Measure (Quotient (QuotientGroup.rightRel (R.subgroupOf T)))}
  [IsFiniteMeasureOnCompacts νT]
  (hνT : HasRightInvariantQuotientMeasure (R.subgroupOf T) νT)

/-- Closed $\mathbb{C}$-subspace of vectors in $L^2((R \cap T) \backslash T, \chi|_T)$ fixed by
an open subgroup $V \le T$. -/
def fixedSubmodule (V : OpenSubgroup T) :
    Submodule ℂ (UnitaryIndSpace (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom) hχT νT) where
  carrier := {w | ∀ v : V, unitaryIndRep hχT hνT v.1 w = w}
  zero_mem' _ := map_zero _
  add_mem' h₁ h₂ v := by rw [map_add, h₁ v, h₂ v]
  smul_mem' _ _ h v := by rw [map_smul, h v]

/-- A vector belongs to `fixedSubmodule` if and only if it is fixed by every element of $V$. -/
@[simp, grind =]
theorem mem_fixedSubmodule_iff (V : OpenSubgroup T)
    (w : UnitaryIndSpace (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom) hχT νT) :
    w ∈ fixedSubmodule hRT hχT hνT V ↔ ∀ v : V, unitaryIndRep hχT hνT v.1 w = w := Iff.rfl

/-- Canonical element of `fixedSubmodule` attached to a right-$V$-invariant function
$\varphi \in C_c^\infty((R \cap T) \backslash T, \chi|_T)$. -/
noncomputable def mkFixedSmooth {V : OpenSubgroup T}
    (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
    (hφ : ∀ (t : T) (v : V), φ.1 (t * v.1) = φ.1 t) :
    fixedSubmodule hRT hχT hνT V :=
  ⟨unitaryIndOfSmooth hχT νT φ, fun v ↦ by
    rw [unitaryIndRep_apply_smooth]
    refine congrArg (unitaryIndOfSmooth hχT νT) (Subtype.ext <| funext fun t ↦ ?_)
    rw [compactEquivSmoothRightLinearEquiv_apply]
    exact hφ t v⟩

/-- Coercion of `mkFixedSmooth` to the ambient induced Hilbert space is `unitaryIndOfSmooth`. -/
@[simp, grind =]
theorem coe_mkFixedSmooth {V : OpenSubgroup T}
    (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
    (hφ : ∀ (t : T) (v : V), φ.1 (t * v.1) = φ.1 t) :
    (mkFixedSmooth hRT hχT hνT φ hφ).1 = unitaryIndOfSmooth hχT νT φ := rfl

/-- Subset of `fixedSubmodule` spanned by images of right-$V$-invariant functions in
$C_c^\infty((R \cap T) \backslash T, \chi|_T)$. -/
def smoothToFixedSet (V : OpenSubgroup T) :
    Set (fixedSubmodule hRT hχT hνT V) :=
  {w | ∃ (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom)),
    (∀ (t : T) (v : V), φ.1 (t * v.1) = φ.1 t) ∧ w.1 = unitaryIndOfSmooth hχT νT φ}

/-- Membership criterion for `smoothToFixedSet`. -/
@[simp, grind =]
theorem mem_smoothToFixedSet_iff (V : OpenSubgroup T) (w : fixedSubmodule hRT hχT hνT V) :
    w ∈ smoothToFixedSet hRT hχT hνT V ↔
      ∃ (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
        (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom)),
      (∀ (t : T) (v : V), φ.1 (t * v.1) = φ.1 t) ∧ w.1 = unitaryIndOfSmooth hχT νT φ := Iff.rfl

/-- The subset `smoothToFixedSet` contains zero and is closed under addition and
$\mathbb{C}$-scalar multiplication. -/
theorem smoothToFixedSet_subspace (V : OpenSubgroup T) :
    ((0 : fixedSubmodule hRT hχT hνT V) ∈ smoothToFixedSet hRT hχT hνT V) ∧
    (∀ {a b}, a ∈ smoothToFixedSet hRT hχT hνT V → b ∈ smoothToFixedSet hRT hχT hνT V →
      a + b ∈ smoothToFixedSet hRT hχT hνT V) ∧
    (∀ (c : ℂ) {a}, a ∈ smoothToFixedSet hRT hχT hνT V →
      c • a ∈ smoothToFixedSet hRT hχT hνT V) := by
  refine ⟨⟨0, fun _ _ ↦ rfl, (map_zero _).symm⟩, ?_, ?_⟩
  · rintro a b ⟨φ₁, h₁, ha⟩ ⟨φ₂, h₂, hb⟩
    exact ⟨φ₁ + φ₂, fun t v ↦ by simp only [Submodule.coe_add, Pi.add_apply, h₁ t v, h₂ t v],
      by change a.1 + b.1 = _; rw [ha, hb, map_add]⟩
  · rintro c a ⟨φ, h, ha⟩
    exact ⟨c • φ, fun t v ↦ by simp only [Submodule.coe_smul, Pi.smul_apply, h t v],
      by change c • a.1 = _; rw [ha, map_smul]⟩

/-- Finite-coset $V$-averaging proves that smooth $V$-fixed functions have dense image in
`fixedSubmodule` whenever $V \le T$ is compact open. -/
theorem dense_smoothToFixedSet [T2Space G] [TotallyDisconnectedSpace G]
    [LocallyCompactSpace T] (V : OpenSubgroup T) (hV : IsCompact (V : Set T)) :
    Dense (smoothToFixedSet hRT hχT hνT V) := by
  classical
  rw [Metric.dense_iff]; intro w ε hε
  obtain ⟨⟨ψ⟩, hψ_dist⟩ := Metric.denseRange_iff.mp
    (UniformSpace.Completion.denseRange_coe (α := UnitaryIndPre (R.subgroupOf T) _ hχT νT))
    w.1 ε hε
  obtain ⟨W, _, hW_inv⟩ := exists_compact_openSubgroup_rightInv ψ
  let H : Subgroup V := W.toSubgroup.subgroupOf V.toSubgroup
  have _ : CompactSpace V := isCompact_iff_compactSpace.mp hV
  have _ : Finite (V ⧸ H) := H.quotient_finite_of_isOpen (W.isOpen.preimage continuous_subtype_val)
  let _ : Fintype (V ⧸ H) := Fintype.ofFinite (V ⧸ H)
  let n : ℕ := Fintype.card (V ⧸ H)
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk (1 : V)⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let avgψ : compactEquivSmoothSubmodule (R.subgroupOf T) _ :=
    (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ q : V ⧸ H,
      compactEquivSmoothRightLinearEquiv (R.subgroupOf T) _ (Quotient.out q).1 ψ
  have hcoe (t : T) : avgψ.1 t =
      (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ q : V ⧸ H, ψ.1 (t * (Quotient.out q).1) := by
    change (((n : ℝ)⁻¹ : ℝ) : ℂ) * (∑ q : V ⧸ H, compactEquivSmoothRightLinearEquiv
      (R.subgroupOf T) _ (Quotient.out q).1 ψ).1 t = _
    rw [coe_finset_sum_smooth]
    exact congrArg ((((n : ℝ)⁻¹ : ℝ) : ℂ) * ·)
      (Finset.sum_congr rfl fun q _ ↦ compactEquivSmoothRightLinearEquiv_apply _ _ _ _ _)
  have havg_inv : ∀ (t : T) (v : V), avgψ.1 (t * v.1) = avgψ.1 t := fun t v ↦ by
    rw [hcoe, hcoe]; congr 1
    let σ : (V ⧸ H) ≃ (V ⧸ H) := MulAction.toPerm v
    refine Fintype.sum_equiv σ _ _ fun q ↦ ?_
    have hHmem : (Quotient.out (σ q))⁻¹ * (v * Quotient.out q) ∈ H := by
      rw [← QuotientGroup.leftRel_apply]
      have h1 : (QuotientGroup.mk (v * Quotient.out q) : V ⧸ H) = σ q := by
        change v • (QuotientGroup.mk (Quotient.out q) : V ⧸ H) = v • q; rw [QuotientGroup.out_eq']
      exact Quotient.exact' ((QuotientGroup.out_eq' (σ q)).trans h1.symm)
    have hval : v.1 * (Quotient.out q).1 = (Quotient.out (σ q)).1 *
        ((Quotient.out (σ q))⁻¹ * (v * Quotient.out q) : V).1 :=
      congrArg Subtype.val (show (v * Quotient.out q : V) =
        Quotient.out (σ q) * ((Quotient.out (σ q))⁻¹ * (v * Quotient.out q)) by group)
    rw [mul_assoc, hval, ← mul_assoc]; exact hW_inv (t * (Quotient.out (σ q)).1) ⟨_, hHmem⟩
  let u : fixedSubmodule hRT hχT hνT V := mkFixedSmooth hRT hχT hνT avgψ havg_inv
  refine ⟨u, ?_, ⟨avgψ, havg_inv, rfl⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_eq_norm]
  have hsub : w.1 - unitaryIndOfSmooth hχT νT avgψ =
      (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ q : V ⧸ H,
        (w.1 - unitaryIndRep hχT hνT (Quotient.out q).1 (unitaryIndOfSmooth hχT νT ψ)) := by
    simp only [avgψ, map_smul, map_sum, unitaryIndRep_apply_smooth, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, smul_sub]
    have hns : Fintype.card (V ⧸ H) • w.1 = (n : ℂ) • w.1 := by rw [← Nat.cast_smul_eq_nsmul ℂ]
    rw [hns, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_ne,
      Complex.ofReal_one, one_smul]
  rw [coe_mkFixedSmooth, hsub, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hterm (q : V ⧸ H) :
      ‖w.1 - unitaryIndRep hχT hνT (Quotient.out q).1 (unitaryIndOfSmooth hχT νT ψ)‖ < ε := by
    rw [← w.2 (Quotient.out q), ← map_sub,
      (ContRepresentation.isUnitary_iff_norm_map _).mp (isUnitary_unitaryIndRep hχT hνT),
      ← dist_eq_norm]
    exact hψ_dist
  have hsum_le := (norm_sum_le _ _).trans_lt
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ hterm q)
  have hmul := mul_lt_mul_of_pos_left hsum_le (inv_pos.mpr (Nat.cast_pos.mpr hn_pos))
  rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_ne,
    one_mul] at hmul

/-- Closed-predicate density induction on `fixedSubmodule` reducing goals to `mkFixedSmooth`. -/
theorem smooth_induction [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace T]
    {V : OpenSubgroup T} {P : fixedSubmodule hRT hχT hνT V → Prop}
    (hV : IsCompact (V : Set T)) (hP : IsClosed {w | P w})
    (hsmooth : ∀ (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
        (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
      (hφ : ∀ (t : T) (v : V), φ.1 (t * v.1) = φ.1 t),
      P (mkFixedSmooth hRT hχT hνT φ hφ))
    (w : fixedSubmodule hRT hχT hνT V) : P w := by
  have hsub : smoothToFixedSet hRT hχT hνT V ⊆ {u | P u} := by
    rintro u ⟨φ, hφ, hu⟩
    have hEq : u = mkFixedSmooth hRT hχT hνT φ hφ := Subtype.ext hu
    rw [hEq]; exact hsmooth φ hφ
  exact closure_minimal hsub hP
    ((dense_smoothToFixedSet hRT hχT hνT V hV).closure_eq.symm ▸ Set.mem_univ w)

section WithGMeasures

variable (hχ : IsUnitaryChar χ)
  [T2Space (Quotient (QuotientGroup.rightRel R))]
  [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
  [BorelSpace (Quotient (QuotientGroup.rightRel R))]
  [MeasurableSpace (Quotient (QuotientGroup.rightRel T))]
  [BorelSpace (Quotient (QuotientGroup.rightRel T))]
  {νTG : Measure (Quotient (QuotientGroup.rightRel T))}
  (νG : Measure (Quotient (QuotientGroup.rightRel R))) [IsFiniteMeasureOnCompacts νG]

private lemma norm_sq_extSmooth
    (hνT : HasRightInvariantQuotientMeasure (R.subgroupOf T) νT)
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
    (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
    (hφ : ∀ (t : T) (v : stabSubgroup T K g₀), φ.1 (t * v.1) = φ.1 t) :
    ‖unitaryIndOfSmooth hχ νG (extSmooth hRT χ K hK g₀ φ hφ)‖ ^ 2 =
      νTG.real (dcosetQ T K g₀) * ‖unitaryIndOfSmooth hχT νT φ‖ ^ 2 := by
  let f := extSmooth hRT χ K hK g₀ φ hφ
  rw [norm_sq_unitaryIndOfSmooth, norm_sq_unitaryIndOfSmooth]
  let F : C_c(Quotient (QuotientGroup.rightRel R), ℝ) :=
    ⟨⟨fun q ↦ (quotientInnerIntegrand hχ f f q).re,
      Complex.continuous_re.comp (continuous_quotientInnerIntegrand hχ f f)⟩,
     (hasCompactSupport_quotientInnerIntegrand hχ f f).comp_left Complex.zero_re⟩
  let c : ℝ := ∫ q, (quotientInnerIntegrand hχT φ φ q).re ∂νT
  let Φ : Quotient (QuotientGroup.rightRel T) → ℝ := (dcosetQ T K g₀).indicator (fun _ ↦ c)
  have hΦ (g : G) : Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT := by
    by_cases hg : g ∈ dcoset T K g₀
    · obtain ⟨t₀, k₀, rfl⟩ := hg
      simp only [Φ, Set.indicator_of_mem ((mem_dcosetQ_mk_iff T K g₀ _).mpr ⟨t₀, k₀, rfl⟩)]
      have hcomp : ∀ q, F (stageEmbed T R q (t₀.1 * g₀ * k₀.1)) =
          (quotientInnerIntegrand hχT φ φ (rightCosetMul (R.subgroupOf T) t₀ q)).re := by
        intro q; induction q using Quotient.inductionOn' with
        | h t =>
          change (conj ((extSmooth hRT χ K hK g₀ φ hφ).1 (t.1 * (t₀.1 * g₀ * k₀.1))) *
            (extSmooth hRT χ K hK g₀ φ hφ).1 (t.1 * (t₀.1 * g₀ * k₀.1))).re =
            (quotientInnerIntegrand hχT φ φ (rightCosetMul (R.subgroupOf T) t₀ (Quotient.mk''
                t))).re
          rw [coe_extSmooth, rightCosetMul_mk, quotientInnerIntegrand_mk,
            show t.1 * (t₀.1 * g₀ * k₀.1) = (t * t₀).1 * g₀ * k₀.1 by simp [mul_assoc],
            extFun_apply_mul hφ (t * t₀) k₀]
      simp_rw [hcomp]
      exact (integral_rightCosetMul_eq (R.subgroupOf T) hνT t₀
        fun q ↦ (quotientInnerIntegrand hχT φ φ q).re).symm
    · simp only [Φ, Set.indicator_of_notMem fun h ↦ hg ((mem_dcosetQ_mk_iff T K g₀ g).mp h)]
      symm; refine integral_eq_zero_of_ae (Eventually.of_forall fun q ↦ ?_)
      induction q using Quotient.inductionOn' with
      | h t =>
        change (conj ((extSmooth hRT χ K hK g₀ φ hφ).1 (t.1 * g)) *
          (extSmooth hRT χ K hK g₀ φ hφ).1 (t.1 * g)).re = 0
        rw [coe_extSmooth, extFun_apply_of_notMem fun ⟨t', k', hEq⟩ ↦ hg ⟨t⁻¹ * t', k', by
          calc g = t.1⁻¹ * (t.1 * g) := (inv_mul_cancel_left t.1 g).symm
            _ = (t⁻¹ * t').1 * g₀ * k'.1 := by rw [hEq]; simp [mul_assoc]⟩]; simp
  change ∫ x, F x ∂νG = νTG.real (dcosetQ T K g₀) * c
  rw [hFub F Φ hΦ, integral_indicator_const c (isOpen_dcosetQ T K g₀).measurableSet, smul_eq_mul]

private lemma extSmooth_wellDefined
    (hνT : HasRightInvariantQuotientMeasure (R.subgroupOf T) νT)
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
    (φ₁ φ₂ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
    (h₁ : ∀ (t : T) (v : stabSubgroup T K g₀), φ₁.1 (t * v.1) = φ₁.1 t)
    (h₂ : ∀ (t : T) (v : stabSubgroup T K g₀), φ₂.1 (t * v.1) = φ₂.1 t)
    (heq : unitaryIndOfSmooth hχT νT φ₁ = unitaryIndOfSmooth hχT νT φ₂) :
    unitaryIndOfSmooth hχ νG (extSmooth hRT χ K hK g₀ φ₁ h₁) =
      unitaryIndOfSmooth hχ νG (extSmooth hRT χ K hK g₀ φ₂ h₂) := by
  have hdiff_inv : ∀ (t : T) (v : stabSubgroup T K g₀),
      (φ₁ - φ₂).1 (t * v.1) = (φ₁ - φ₂).1 t := fun t v ↦ by
    simp only [Submodule.coe_sub, Pi.sub_apply, h₁ t v, h₂ t v]
  have hsub_ext : extSmooth hRT χ K hK g₀ φ₁ h₁ - extSmooth hRT χ K hK g₀ φ₂ h₂ =
      extSmooth hRT χ K hK g₀ (φ₁ - φ₂) hdiff_inv :=
    Subtype.ext <| funext fun x ↦ by
      rw [Submodule.coe_sub, Pi.sub_apply, coe_extSmooth, coe_extSmooth, coe_extSmooth]
      by_cases hx : x ∈ dcoset T K g₀
      · obtain ⟨t, k, rfl⟩ := hx
        rw [extFun_apply_mul h₁ t k, extFun_apply_mul h₂ t k, extFun_apply_mul hdiff_inv t k]; rfl
      · simp [extFun_apply_of_notMem hx]
  refine sub_eq_zero.mp <| norm_le_zero_iff.mp ?_
  rw [← map_sub, hsub_ext]
  have hsq := norm_sq_extSmooth hRT hχT hχ νG hνT hFub K hK g₀ (φ₁ - φ₂) hdiff_inv
  rw [map_sub, heq, sub_self, norm_zero, sq_eq_zero_iff.mpr rfl, mul_zero] at hsq
  exact (sq_eq_zero_iff.mp hsq).le

/-- Extends an element of the smooth fixed-coset slice set on $(R \cap T) \backslash T$ around
$g_0 \in G$ to the induced Hilbert space on $R \backslash G$. -/
noncomputable def extOnSmoothSet
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
    (x : smoothToFixedSet hRT hχT hνT (stabSubgroup T K g₀)) : UnitaryIndSpace R χ hχ νG := by
  classical
  have hx : ∃ (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom)),
    (∀ (t : T) (v : stabSubgroup T K g₀), φ.1 (t * v.1) = φ.1 t) ∧
      x.1.1 = unitaryIndOfSmooth hχT νT φ := x.2
  exact unitaryIndOfSmooth hχ νG (extSmooth hRT χ K hK g₀ hx.choose hx.choose_spec.1)

/-- `extOnSmoothSet` evaluates to `unitaryIndOfSmooth` of `extSmooth` for any representing smooth
stabilizer-invariant slice, independent of the chosen representative. -/
theorem extOnSmoothSet_eq
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
    (x : smoothToFixedSet hRT hχT hνT (stabSubgroup T K g₀))
    (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
    (hφ : ∀ (t : T) (v : stabSubgroup T K g₀), φ.1 (t * v.1) = φ.1 t)
    (hxeq : x.1.1 = unitaryIndOfSmooth hχT νT φ) :
    extOnSmoothSet hRT hχT hνT hχ νG K hK g₀ x =
      unitaryIndOfSmooth hχ νG (extSmooth hRT χ K hK g₀ φ hφ) := by
  classical
  have hx : ∃ (ψ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom)),
    (∀ (t : T) (v : stabSubgroup T K g₀), ψ.1 (t * v.1) = ψ.1 t) ∧
      x.1.1 = unitaryIndOfSmooth hχT νT ψ := x.2
  exact extSmooth_wellDefined hRT hχT hχ νG hνT hFub K hK g₀ hx.choose φ
    hx.choose_spec.1 hφ (hx.choose_spec.2.symm.trans hxeq)

/-- `extOnSmoothSet` preserves addition on `smoothToFixedSet`. -/
theorem extOnSmoothSet_add
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
    (x₁ x₂ : smoothToFixedSet hRT hχT hνT (stabSubgroup T K g₀)) :
    extOnSmoothSet hRT hχT hνT hχ νG K hK g₀
      ⟨x₁.1 + x₂.1, (smoothToFixedSet_subspace hRT hχT hνT _).2.1 x₁.2 x₂.2⟩ =
      extOnSmoothSet hRT hχT hνT hχ νG K hK g₀ x₁ +
      extOnSmoothSet hRT hχT hνT hχ νG K hK g₀ x₂ := by
  obtain ⟨φ₁, h₁, hx₁⟩ := x₁.2; obtain ⟨φ₂, h₂, hx₂⟩ := x₂.2
  have h₁₂ : ∀ (t : T) (v : stabSubgroup T K g₀),
      (φ₁ + φ₂).1 (t * v.1) = (φ₁ + φ₂).1 t := fun t v ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, h₁ t v, h₂ t v]
  have hadd_ext : extSmooth hRT χ K hK g₀ (φ₁ + φ₂) h₁₂ =
      extSmooth hRT χ K hK g₀ φ₁ h₁ + extSmooth hRT χ K hK g₀ φ₂ h₂ :=
    Subtype.ext <| funext fun y ↦ by
      rw [Submodule.coe_add, Pi.add_apply, coe_extSmooth, coe_extSmooth, coe_extSmooth]
      by_cases hy : y ∈ dcoset T K g₀
      · obtain ⟨t, k, rfl⟩ := hy
        rw [extFun_apply_mul h₁₂ t k, extFun_apply_mul h₁ t k, extFun_apply_mul h₂ t k]; rfl
      · simp [extFun_apply_of_notMem hy]
  rw [extOnSmoothSet_eq hRT hχT hνT hχ νG hFub K hK g₀ _ (φ₁ + φ₂) h₁₂
      (by change x₁.1.1 + x₂.1.1 = _; rw [hx₁, hx₂, map_add]),
    extOnSmoothSet_eq hRT hχT hνT hχ νG hFub K hK g₀ x₁ φ₁ h₁ hx₁,
    extOnSmoothSet_eq hRT hχT hνT hχ νG hFub K hK g₀ x₂ φ₂ h₂ hx₂, hadd_ext, map_add]

/-- `extOnSmoothSet` commutes with $\mathbb{C}$-scalar multiplication on `smoothToFixedSet`. -/
theorem extOnSmoothSet_smul
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G) (c : ℂ)
    (x : smoothToFixedSet hRT hχT hνT (stabSubgroup T K g₀)) :
    extOnSmoothSet hRT hχT hνT hχ νG K hK g₀
      ⟨c • x.1, (smoothToFixedSet_subspace hRT hχT hνT _).2.2 c x.2⟩ =
      c • extOnSmoothSet hRT hχT hνT hχ νG K hK g₀ x := by
  obtain ⟨φ, hφ, hx⟩ := x.2
  have hc : ∀ (t : T) (v : stabSubgroup T K g₀), (c • φ).1 (t * v.1) = (c • φ).1 t :=
    fun t v ↦ by simp only [Submodule.coe_smul, Pi.smul_apply, hφ t v]
  have hsmul_ext : extSmooth hRT χ K hK g₀ (c • φ) hc = c • extSmooth hRT χ K hK g₀ φ hφ :=
    Subtype.ext <| funext fun y ↦ by
      rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, coe_extSmooth, coe_extSmooth]
      by_cases hy : y ∈ dcoset T K g₀
      · obtain ⟨t, k, rfl⟩ := hy
        rw [extFun_apply_mul hc t k, extFun_apply_mul hφ t k]; rfl
      · simp [extFun_apply_of_notMem hy]
  rw [extOnSmoothSet_eq hRT hχT hνT hχ νG hFub K hK g₀ _ (c • φ) hc
      (by change c • x.1.1 = _; rw [hx, map_smul]),
    extOnSmoothSet_eq hRT hχT hνT hχ νG hFub K hK g₀ x φ hφ hx, hsmul_ext, map_smul]

/-- Norm bound for `extOnSmoothSet` with constant `Real.sqrt (νTG.real (dcosetQ T K g₀))`. -/
theorem norm_extOnSmoothSet_le
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
    (x : smoothToFixedSet hRT hχT hνT (stabSubgroup T K g₀)) :
    ‖extOnSmoothSet hRT hχT hνT hχ νG K hK g₀ x‖ ≤
      Real.sqrt (νTG.real (dcosetQ T K g₀)) * ‖x.1‖ := by
  obtain ⟨φ, hφ, hx⟩ := x.2
  rw [extOnSmoothSet_eq hRT hχT hνT hχ νG hFub K hK g₀ x φ hφ hx]
  have hsq : ‖unitaryIndOfSmooth hχ νG (extSmooth hRT χ K hK g₀ φ hφ)‖ ^ 2 =
      (Real.sqrt (νTG.real (dcosetQ T K g₀)) * ‖x.1‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
    have h := norm_sq_extSmooth hRT hχT hχ νG hνT hFub K hK g₀ φ hφ
    rwa [← hx] at h
  nlinarith [norm_nonneg (unitaryIndOfSmooth hχ νG (extSmooth hRT χ K hK g₀ φ hφ)),
    mul_nonneg (Real.sqrt_nonneg (νTG.real (dcosetQ T K g₀))) (norm_nonneg x.1),
    sq_nonneg (Real.sqrt (νTG.real (dcosetQ T K g₀)) * ‖x.1‖ -
      ‖unitaryIndOfSmooth hχ νG (extSmooth hRT χ K hK g₀ φ hφ)‖)]

section WithTotallyDisconnected

variable [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace T]

/-- Continuous linear extension of `extSmooth` from the dense smooth $V$-fixed subset to the
closed Hilbert $V$-fixed subspace via `extendCLMOfDenseSet`. -/
noncomputable def extHat (hT_closed : IsClosed (T : Set G))
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G) :
    fixedSubmodule hRT hχT hνT (stabSubgroup T K g₀) →L[ℂ] UnitaryIndSpace R χ hχ νG :=
  extendCLMOfDenseSet
    (dense_smoothToFixedSet hRT hχT hνT (stabSubgroup T K g₀) (isCompact_stabSubgroup hT_closed hK
        g₀))
    (smoothToFixedSet_subspace hRT hχT hνT _).1
    (smoothToFixedSet_subspace hRT hχT hνT _).2.1
    (smoothToFixedSet_subspace hRT hχT hνT _).2.2
    (extOnSmoothSet hRT hχT hνT hχ νG K hK g₀)
    (extOnSmoothSet_add hRT hχT hνT hχ νG hFub K hK g₀)
    (extOnSmoothSet_smul hRT hχT hνT hχ νG hFub K hK g₀)
    (norm_extOnSmoothSet_le hRT hχT hνT hχ νG hFub K hK g₀)

/-- On smooth stabilizer-invariant vectors `mkFixedSmooth`, `extHat` agrees with
`unitaryIndOfSmooth` applied to `extSmooth`. -/
theorem extHat_smooth (hT_closed : IsClosed (T : Set G))
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
    (φ : compactEquivSmoothSubmodule (R.subgroupOf T)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hRT).toMonoidHom))
    (hφ : ∀ (t : T) (v : stabSubgroup T K g₀), φ.1 (t * v.1) = φ.1 t) :
    extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀ (mkFixedSmooth hRT hχT hνT φ hφ) =
      unitaryIndOfSmooth hχ νG (extSmooth hRT χ K hK g₀ φ hφ) := by
  let w := mkFixedSmooth hRT hχT hνT φ hφ
  have hwS : w ∈ smoothToFixedSet hRT hχT hνT (stabSubgroup T K g₀) := ⟨φ, hφ, rfl⟩
  exact (extendCLMOfDenseSet_apply
    (dense_smoothToFixedSet hRT hχT hνT (stabSubgroup T K g₀) (isCompact_stabSubgroup hT_closed hK
        g₀))
    (smoothToFixedSet_subspace hRT hχT hνT _).1
    (smoothToFixedSet_subspace hRT hχT hνT _).2.1
    (smoothToFixedSet_subspace hRT hχT hνT _).2.2
    (extOnSmoothSet hRT hχT hνT hχ νG K hK g₀)
    (extOnSmoothSet_add hRT hχT hνT hχ νG hFub K hK g₀)
    (extOnSmoothSet_smul hRT hχT hνT hχ νG hFub K hK g₀)
    (norm_extOnSmoothSet_le hRT hχT hνT hχ νG hFub K hK g₀) ⟨w, hwS⟩).trans
    (extOnSmoothSet_eq hRT hχT hνT hχ νG hFub K hK g₀ ⟨w, hwS⟩ φ hφ rfl)

/-- Squared-norm identity for `extHat`, scaling the squared norm of `w` by the real quotient
measure `νTG.real (dcosetQ T K g₀)`. -/
theorem norm_sq_extHat (hT_closed : IsClosed (T : Set G))
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ : G)
    (w : fixedSubmodule hRT hχT hνT (stabSubgroup T K g₀)) :
    ‖extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀ w‖ ^ 2 =
      νTG.real (dcosetQ T K g₀) * ‖w.1‖ ^ 2 := by
  refine smooth_induction hRT hχT hνT (isCompact_stabSubgroup hT_closed hK g₀)
    (isClosed_eq ((continuous_pow 2).comp (continuous_norm.comp
      (extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀).continuous))
      (continuous_const.mul ((continuous_pow 2).comp
        (continuous_norm.comp continuous_subtype_val))))
    (fun φ hφ ↦ ?_) w
  change ‖extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀ (mkFixedSmooth hRT hχT hνT φ hφ)‖ ^ 2 =
    νTG.real (dcosetQ T K g₀) * ‖(mkFixedSmooth hRT hχT hνT φ hφ).1‖ ^ 2
  rw [extHat_smooth hRT hχT hνT hχ νG hT_closed hFub K hK g₀ φ hφ, coe_mkFixedSmooth]
  exact norm_sq_extSmooth hRT hχT hχ νG hνT hFub K hK g₀ φ hφ

/-- Vectors extended by `extHat` on disjoint $(T, K)$-double cosets are orthogonal in
$L^2(R \backslash G, \chi)$. -/
theorem inner_extHat_eq_zero (hT_closed : IsClosed (T : Set G))
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {g₁ g₂ : G}
    (hd : Disjoint (dcoset T K g₁) (dcoset T K g₂))
    (w₁ : fixedSubmodule hRT hχT hνT (stabSubgroup T K g₁))
    (w₂ : fixedSubmodule hRT hχT hνT (stabSubgroup T K g₂)) :
    ⟪extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₁ w₁,
      extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₂ w₂⟫_ℂ = 0 := by
  refine smooth_induction hRT hχT hνT (isCompact_stabSubgroup hT_closed hK g₁)
    (isClosed_eq ((extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₁).continuous.inner
        continuous_const)
      continuous_const) (fun φ₁ hφ₁ ↦ ?_) w₁
  refine smooth_induction hRT hχT hνT (isCompact_stabSubgroup hT_closed hK g₂)
    (isClosed_eq (continuous_const.inner (extHat hRT hχT hνT hχ νG hT_closed hFub K hK
        g₂).continuous)
      continuous_const) (fun φ₂ hφ₂ ↦ ?_) w₂
  change ⟪extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₁ (mkFixedSmooth hRT hχT hνT φ₁ hφ₁),
      extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₂ (mkFixedSmooth hRT hχT hνT φ₂ hφ₂)⟫_ℂ = 0
  rw [extHat_smooth hRT hχT hνT hχ νG hT_closed hFub K hK g₁ φ₁ hφ₁,
    extHat_smooth hRT hχT hνT hχ νG hT_closed hFub K hK g₂ φ₂ hφ₂]
  have hcoe (f : compactEquivSmoothSubmodule R χ) :
      unitaryIndOfSmooth hχ νG f = ((⟨f⟩ : UnitaryIndPre R χ hχ νG) : UnitaryIndSpace R χ hχ νG)
          := rfl
  rw [hcoe, hcoe, UniformSpace.Completion.inner_coe, UnitaryIndPre.inner_mk]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun q ↦ ?_)
  induction q using Quotient.inductionOn' with
  | h x =>
    rw [quotientInnerIntegrand_mk, Pi.zero_apply, coe_extSmooth, coe_extSmooth]
    by_cases h1 : x ∈ dcoset T K g₁
    · rw [extFun_apply_of_notMem (Set.disjoint_left.mp hd h1), mul_zero]
    · rw [extFun_apply_of_notMem h1, map_zero, zero_mul]

/-- Right translation under `unitaryIndRep` by $g \in G$ intertwines `extHat` at $(K, g_0)$ with
`extHat` at $(g K g^{-1}, g_0 g^{-1})$. -/
theorem extHat_rightTranslate (hT_closed : IsClosed (T : Set G))
    (hνG : HasRightInvariantQuotientMeasure R νG)
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g₀ g : G)
    (w : fixedSubmodule hRT hχT hνT (stabSubgroup T K g₀)) :
    unitaryIndRep hχ hνG g (extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀ w) =
      extHat hRT hχT hνT hχ νG hT_closed hFub (conjOpenSubgroup g K)
        (isCompact_conjOpenSubgroup g hK) (g₀ * g⁻¹)
        ⟨w.1, fun v ↦ w.2 ⟨v.1, by
          have hv : g⁻¹ * ((g₀ * g⁻¹)⁻¹ * v.1.1 * (g₀ * g⁻¹)) * g ∈ K := v.2
          rw [mem_stabSubgroup_iff]
          rwa [show g₀⁻¹ * v.1.1 * g₀ = g⁻¹ * ((g₀ * g⁻¹)⁻¹ * v.1.1 * (g₀ * g⁻¹)) * g by group]⟩⟩
              := by
  let hK' := isCompact_conjOpenSubgroup g hK
  have hv_mem (v : stabSubgroup T (conjOpenSubgroup g K) (g₀ * g⁻¹)) : v.1 ∈ stabSubgroup T K g₀
      := by
    have hv : g⁻¹ * ((g₀ * g⁻¹)⁻¹ * v.1.1 * (g₀ * g⁻¹)) * g ∈ K := v.2
    rw [mem_stabSubgroup_iff]
    rwa [show g₀⁻¹ * v.1.1 * g₀ = g⁻¹ * ((g₀ * g⁻¹)⁻¹ * v.1.1 * (g₀ * g⁻¹)) * g by group]
  let incl : fixedSubmodule hRT hχT hνT (stabSubgroup T K g₀) →L[ℂ]
      fixedSubmodule hRT hχT hνT (stabSubgroup T (conjOpenSubgroup g K) (g₀ * g⁻¹)) :=
    LinearIsometry.toContinuousLinearMap
      { toFun := fun u ↦ ⟨u.1, fun v ↦ u.2 ⟨v.1, hv_mem v⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun _ ↦ rfl }
  change unitaryIndRep hχ hνG g (extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀ w) =
    extHat hRT hχT hνT hχ νG hT_closed hFub (conjOpenSubgroup g K) hK' (g₀ * g⁻¹) (incl w)
  refine smooth_induction hRT hχT hνT (isCompact_stabSubgroup hT_closed hK g₀)
    (isClosed_eq ((unitaryIndRep hχ hνG g).continuous.comp
      (extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀).continuous)
      ((extHat hRT hχT hνT hχ νG hT_closed hFub
        (conjOpenSubgroup g K) hK' (g₀ * g⁻¹)).continuous.comp incl.continuous))
    (fun φ hφ ↦ ?_) w
  have hφ' : ∀ (t : T) (v : stabSubgroup T (conjOpenSubgroup g K) (g₀ * g⁻¹)),
      φ.1 (t * v.1) = φ.1 t := fun t v ↦ hφ t ⟨v.1, hv_mem v⟩
  change unitaryIndRep hχ hνG g
      (extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀ (mkFixedSmooth hRT hχT hνT φ hφ)) =
    extHat hRT hχT hνT hχ νG hT_closed hFub (conjOpenSubgroup g K) hK' (g₀ * g⁻¹)
      (mkFixedSmooth hRT hχT hνT φ hφ')
  rw [extHat_smooth hRT hχT hνT hχ νG hT_closed hFub K hK g₀ φ hφ, unitaryIndRep_apply_smooth,
    extHat_smooth hRT hχT hνT hχ νG hT_closed hFub (conjOpenSubgroup g K) hK' (g₀ * g⁻¹) φ hφ']
  refine congrArg (unitaryIndOfSmooth hχ νG) (Subtype.ext <| funext fun x ↦ ?_)
  rw [compactEquivSmoothRightLinearEquiv_apply, coe_extSmooth, coe_extSmooth]
  by_cases hx : x ∈ dcoset T (conjOpenSubgroup g K) (g₀ * g⁻¹)
  · obtain ⟨t, k', rfl⟩ := hx
    have hk : g⁻¹ * k'.1 * g ∈ K := k'.2
    rw [show t.1 * (g₀ * g⁻¹) * k'.1 * g = t.1 * g₀ * (⟨g⁻¹ * k'.1 * g, hk⟩ : K).1 by
        change t.1 * (g₀ * g⁻¹) * k'.1 * g = t.1 * g₀ * (g⁻¹ * k'.1 * g); group,
      extFun_apply_mul hφ t ⟨g⁻¹ * k'.1 * g, hk⟩, extFun_apply_mul hφ' t k']
  · rw [extFun_apply_of_notMem fun ⟨t, k, hEq⟩ ↦ hx
        ⟨t, ⟨g * k.1 * g⁻¹, by rw [mem_conjOpenSubgroup_iff]; simp [mul_assoc]⟩, by
          calc x = (x * g) * g⁻¹ := (mul_inv_cancel_right x g).symm
            _ = t.1 * (g₀ * g⁻¹) * (g * k.1 * g⁻¹) := by rw [hEq]; group⟩,
      extFun_apply_of_notMem hx]

/-- Invariance of `extHat` under changing the $(T, K)$-double-coset representative
$g_0' = t_0 g_0 k_0$ combined with left translation by `unitaryIndRep` at $t_0$. -/
theorem extHat_changeRep (hT_closed : IsClosed (T : Set G))
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {g₀ g₀' : G} {t₀ : T} {k₀ : K}
    (hg : g₀' = t₀.1 * g₀ * k₀.1)
    (w : fixedSubmodule hRT hχT hνT (stabSubgroup T K g₀)) :
    extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀'
      ⟨unitaryIndRep hχT hνT t₀ w.1, fun v' ↦ by
        have hcomp (a b : T) (x) :
            unitaryIndRep hχT hνT a (unitaryIndRep hχT hνT b x) =
              unitaryIndRep hχT hνT (a * b) x := by rw [map_mul, mul_apply_eq_comp]
        rw [hcomp, show v'.1 * t₀ = t₀ * (t₀⁻¹ * v'.1 * t₀) by group, ← hcomp,
          w.2 ⟨_, stabSubgroup_conj_mem hg v'⟩]⟩ =
      extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀ w := by
  have hcomp (a b : T) (x) :
      unitaryIndRep hχT hνT a (unitaryIndRep hχT hνT b x) =
        unitaryIndRep hχT hνT (a * b) x := by rw [map_mul, mul_apply_eq_comp]
  let shift : fixedSubmodule hRT hχT hνT (stabSubgroup T K g₀) →L[ℂ]
      fixedSubmodule hRT hχT hνT (stabSubgroup T K g₀') :=
    LinearIsometry.toContinuousLinearMap
      { toFun := fun u ↦ ⟨unitaryIndRep hχT hνT t₀ u.1, fun v' ↦ by
          rw [hcomp, show v'.1 * t₀ = t₀ * (t₀⁻¹ * v'.1 * t₀) by group, ← hcomp,
            u.2 ⟨_, stabSubgroup_conj_mem hg v'⟩]⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
        norm_map' := fun u ↦ (ContRepresentation.isUnitary_iff_norm_map _).mp
          (isUnitary_unitaryIndRep hχT hνT) t₀ u.1 }
  change extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀' (shift w) =
    extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀ w
  refine smooth_induction hRT hχT hνT (isCompact_stabSubgroup hT_closed hK g₀)
    (isClosed_eq ((extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀').continuous.comp
        shift.continuous)
      (extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀).continuous) (fun φ hφ ↦ ?_) w
  let φ' := compactEquivSmoothRightLinearEquiv (R.subgroupOf T) _ t₀ φ
  have hφ' : ∀ (t : T) (v' : stabSubgroup T K g₀'), φ'.1 (t * v'.1) = φ'.1 t := fun t v' ↦ by
    rw [compactEquivSmoothRightLinearEquiv_apply, compactEquivSmoothRightLinearEquiv_apply]
    rw [show t * v'.1 * t₀ = (t * t₀) * (t₀⁻¹ * v'.1 * t₀) by group]
    exact hφ (t * t₀) ⟨_, stabSubgroup_conj_mem hg v'⟩
  have hshift_eq : shift (mkFixedSmooth hRT hχT hνT φ hφ) = mkFixedSmooth hRT hχT hνT φ' hφ' :=
    Subtype.ext (unitaryIndRep_apply_smooth hχT hνT t₀ φ)
  change extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀' (shift (mkFixedSmooth hRT hχT hνT φ hφ)) =
    extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀ (mkFixedSmooth hRT hχT hνT φ hφ)
  rw [hshift_eq, extHat_smooth hRT hχT hνT hχ νG hT_closed hFub K hK g₀' φ' hφ',
    extHat_smooth hRT hχT hνT hχ νG hT_closed hFub K hK g₀ φ hφ]
  refine congrArg (unitaryIndOfSmooth hχ νG) (Subtype.ext <| funext fun x ↦ ?_)
  rw [coe_extSmooth, coe_extSmooth]
  have hdeq : dcoset T K g₀' = dcoset T K g₀ := dcoset_eq_of_mem ⟨t₀, k₀, hg⟩
  by_cases hx : x ∈ dcoset T K g₀'
  · obtain ⟨t, k, rfl⟩ := hx
    rw [extFun_apply_mul hφ' t k,
      show t.1 * g₀' * k.1 = (t * t₀).1 * g₀ * (k₀ * k).1 by rw [hg]; simp [mul_assoc],
      extFun_apply_mul hφ (t * t₀) (k₀ * k), compactEquivSmoothRightLinearEquiv_apply]
  · rw [extFun_apply_of_notMem hx, extFun_apply_of_notMem (hdeq ▸ hx)]

/-- Finite additivity of `extHat` across a pairwise disjoint refinement of $T g_0 K$ into
$(T, K')$-double cosets for an open subgroup $K' \subseteq K$. -/
theorem extHat_refine (hT_closed : IsClosed (T : Set G))
    (hFub : ∀ (F : C_c(Quotient (QuotientGroup.rightRel R), ℝ))
      (Φ : Quotient (QuotientGroup.rightRel T) → ℝ),
      (∀ g : G, Φ (Quotient.mk'' g) = ∫ q, F (stageEmbed T R q g) ∂νT) →
      ∫ x, F x ∂νG = ∫ y, Φ y ∂νTG)
    {K K' : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hK' : IsCompact (K' : Set G))
    (hKK' : (K' : Set G) ⊆ (K : Set G)) (g₀ : G) (A : Finset K)
    (hdisj : ∀ k₁ ∈ A, ∀ k₂ ∈ A, k₁ ≠ k₂ →
      Disjoint (dcoset T K' (g₀ * k₁.1)) (dcoset T K' (g₀ * k₂.1)))
    (hcov : dcoset T K g₀ = ⋃ k ∈ A, dcoset T K' (g₀ * k.1))
    (w : fixedSubmodule hRT hχT hνT (stabSubgroup T K g₀)) :
    extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀ w =
      ∑ k ∈ A, extHat hRT hχT hνT hχ νG hT_closed hFub K' hK' (g₀ * k.1)
        ⟨w.1, fun v ↦ w.2 ⟨v.1, by
          have hv : (g₀ * k.1)⁻¹ * v.1.1 * (g₀ * k.1) ∈ K' := v.2
          rw [mem_stabSubgroup_iff]
          rw [show g₀⁻¹ * v.1.1 * g₀ = k.1 * ((g₀ * k.1)⁻¹ * v.1.1 * (g₀ * k.1)) * k.1⁻¹ by group]
          exact K.mul_mem (K.mul_mem k.2 (hKK' hv)) (K.inv_mem k.2)⟩⟩ := by
  have hv_mem (k : K) (v : stabSubgroup T K' (g₀ * k.1)) : v.1 ∈ stabSubgroup T K g₀ := by
    have hv : (g₀ * k.1)⁻¹ * v.1.1 * (g₀ * k.1) ∈ K' := v.2
    rw [mem_stabSubgroup_iff]
    rw [show g₀⁻¹ * v.1.1 * g₀ = k.1 * ((g₀ * k.1)⁻¹ * v.1.1 * (g₀ * k.1)) * k.1⁻¹ by group]
    exact K.mul_mem (K.mul_mem k.2 (hKK' hv)) (K.inv_mem k.2)
  let incl (k : K) : fixedSubmodule hRT hχT hνT (stabSubgroup T K g₀) →L[ℂ]
      fixedSubmodule hRT hχT hνT (stabSubgroup T K' (g₀ * k.1)) :=
    LinearIsometry.toContinuousLinearMap
      { toFun := fun u ↦ ⟨u.1, fun v ↦ u.2 ⟨v.1, hv_mem k v⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun _ ↦ rfl }
  let termCLM (k : K) := (extHat hRT hχT hνT hχ νG hT_closed hFub K' hK' (g₀ * k.1)).comp (incl k)
  let rhs := ∑ k ∈ A, termCLM k
  have hrhs_eq (u : fixedSubmodule hRT hχT hνT (stabSubgroup T K g₀)) :
      rhs u = ∑ k ∈ A, termCLM k u := sum_apply A termCLM u
  rw [show (∑ k ∈ A, extHat hRT hχT hνT hχ νG hT_closed hFub K' hK' (g₀ * k.1)
      ⟨w.1, fun v ↦ w.2 ⟨v.1, hv_mem k v⟩⟩) = rhs w from (hrhs_eq w).symm]
  refine smooth_induction hRT hχT hνT (isCompact_stabSubgroup hT_closed hK g₀)
    (isClosed_eq (extHat hRT hχT hνT hχ νG hT_closed hFub K hK g₀).continuous rhs.continuous)
    (fun φ hφ ↦ ?_) w
  rw [hrhs_eq, extHat_smooth hRT hχT hνT hχ νG hT_closed hFub K hK g₀ φ hφ]
  have hterm (k : K) :
      termCLM k (mkFixedSmooth hRT hχT hνT φ hφ) =
      unitaryIndOfSmooth hχ νG
        (extSmooth hRT χ K' hK' (g₀ * k.1) φ (fun t v ↦ hφ t ⟨v.1, hv_mem k v⟩)) :=
    extHat_smooth hRT hχT hνT hχ νG hT_closed hFub K' hK' (g₀ * k.1) φ
      (fun t v ↦ hφ t ⟨v.1, hv_mem k v⟩)
  simp_rw [hterm, ← map_sum]
  refine congrArg (unitaryIndOfSmooth hχ νG) (Subtype.ext <| funext fun x ↦ ?_)
  rw [coe_extSmooth, coe_finset_sum_smooth]; simp_rw [coe_extSmooth]
  by_cases hx : x ∈ dcoset T K g₀
  · obtain ⟨k₀, hk₀A, hxk₀⟩ := Set.mem_iUnion₂.mp (hcov ▸ hx)
    rw [Finset.sum_eq_single k₀
      (fun k hk hne ↦ extFun_apply_of_notMem
        (Set.disjoint_left.mp (hdisj k₀ hk₀A k hk hne.symm) hxk₀))
      (fun hnot ↦ absurd hk₀A hnot)]
    obtain ⟨t, k', rfl⟩ := hxk₀
    rw [extFun_apply_mul (fun t v ↦ hφ t ⟨v.1, hv_mem k₀ v⟩) t k',
      show t.1 * (g₀ * k₀.1) * k'.1 = t.1 * g₀ * (k₀ * ⟨k'.1, hKK' k'.2⟩).1 by simp [mul_assoc],
      extFun_apply_mul hφ t (k₀ * ⟨k'.1, hKK' k'.2⟩)]
  · rw [extFun_apply_of_notMem hx, Finset.sum_eq_zero fun k hk ↦
      extFun_apply_of_notMem fun hxk ↦ hx (hcov ▸ Set.mem_biUnion hk hxk)]

end WithTotallyDisconnected

end WithGMeasures

end SingleStage

end ContRepresentation
