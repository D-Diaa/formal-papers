/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.KreinSpace.Power
public import PaperLib.Analysis.InnerProductSpace.KreinSpace.Regular
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.SupIndep

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Finite and Infinite Orthogonal Sums of Regular Subspaces in Complex Kreĭn Spaces

Theory of finite and unconditional infinite orthogonal sums of regular subspaces in complex Kreĭn
spaces, built under standard Lean axioms on top of
`PaperLib.Analysis.InnerProductSpace.KreinSpace.Regular` and
`PaperLib.Analysis.InnerProductSpace.KreinSpace.Power`:

1. **Finite orthogonal sums of regular subspaces**: pairwise Kreĭn-orthogonal regular subspaces
   are lattice-independent, have regular supremum with additive Kreĭn projections, finite product
   `KreinSpace` structure `PaperLib.KreinSpace.instPi`, and canonical Kreĭn space isomorphism
   `PaperLib.KreinSpace.orthogonalSumEquivOfFintype`.
2. **Unconditional infinite orthogonal sums of regular subspaces**: six-way equivalence
   (`PaperLib.KreinSpace.orthogonalSum_tfae`) between uniform operator-norm bounds on finite
   partial sums, unconditional strong-operator convergence of the projection series, similarity in
   the same universe to pairwise orthogonal self-adjoint Hilbert projections, global
   square-summability of projections, and regularity of the closed span paired with
   square-summability on the closed span, together with coordinate synthesis and indefinite
   Parseval summation.
3. **Concrete infinite-dimensional witness**: explicit witness on `KreinPow ℕ (WithLp 2 (ℂ × ℂ))`
   of infinitely many pairwise orthogonal indefinite regular subspaces with unconditionally
   summable Kreĭn projections.

## Main declarations

* `PaperLib.KreinSpace.AreKreinOrthogonal.iSup_left`,
  `PaperLib.KreinSpace.AreKreinOrthogonal.iSup_right`,
  `PaperLib.KreinSpace.isRegular_biSup_finset`, `PaperLib.KreinSpace.proj_biSup_finset`,
  `PaperLib.KreinSpace.supIndep_of_isRegular_pairwise_orthogonal`,
  `PaperLib.KreinSpace.iSupIndep_of_isRegular_pairwise_orthogonal`,
  `PaperLib.KreinSpace.isRegular_iSup_of_finite`, `PaperLib.KreinSpace.proj_iSup_of_fintype`,
  `PaperLib.KreinSpace.instPi`, `PaperLib.KreinSpace.orthogonalSumEquivOfFintype`,
  `PaperLib.KreinSpace.isKreinIso_orthogonalSumEquivOfFintype`.
* `PaperLib.ContinuousLinearMap.IsKreinProj.of_hasSum_pairwise_orthogonal`,
  `PaperLib.KreinSpace.isKreinProj_and_range_ker_of_hasSum_proj`,
  `PaperLib.KreinSpace.orthogonalSum_tfae`,
  `PaperLib.KreinSpace.exists_opNorm_sum_le_iff_exists_hasSum_proj`,
  `PaperLib.KreinSpace.exists_hasSum_proj_iff_hilbertSimilarity`,
  `PaperLib.KreinSpace.exists_hasSum_proj_iff_isRegular_and_isSquareSummable`,
  `PaperLib.KreinSpace.hasSum_coord_iff_isSquareSummable_of_hasSum_proj`,
  `PaperLib.KreinSpace.existsUnique_hasSum_mem_topologicalClosure_of_hasSum_proj`,
  `PaperLib.KreinSpace.hasSum_kreinInner_of_hasSum_proj`.
-/

public section

open Filter Topology
open scoped InnerProductSpace ENNReal

namespace PaperLib

open KreinSpace
open scoped KreinSpace

universe u v w

private structure HilbertCopy (α : Type u) where
  of :: val : α

/-! ### 1. Finite Orthogonal Sums of Regular Subspaces -/

namespace KreinSpace

section FiniteOrthogonalSums

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

/-- Kreĭn orthogonality is preserved under arbitrary suprema on the left. -/
theorem AreKreinOrthogonal.iSup_left {ι : Sort*} {M : ι → Submodule ℂ H} {N : Submodule ℂ H}
    (h : ∀ i, AreKreinOrthogonal (M i) N) : AreKreinOrthogonal (⨆ i, M i) N := by
  rw [areKreinOrthogonal_iff_le_kreinOrthogonal_left]
  exact iSup_le fun i ↦ areKreinOrthogonal_iff_le_kreinOrthogonal_left.mp (h i)

/-- Kreĭn orthogonality is preserved under arbitrary suprema on the right. -/
theorem AreKreinOrthogonal.iSup_right {ι : Sort*} {N : Submodule ℂ H} {M : ι → Submodule ℂ H}
    (h : ∀ i, AreKreinOrthogonal N (M i)) : AreKreinOrthogonal N (⨆ i, M i) :=
  (AreKreinOrthogonal.iSup_left fun i ↦ (h i).symm).symm

private lemma areKreinOrthogonal_biSup_right {ι : Type v} [DecidableEq ι] {M : ι → Submodule ℂ H}
    {a : ι} {t : Finset ι} (ha : a ∉ t)
    (horth : ((insert a t : Finset ι) : Set ι).Pairwise
      (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    AreKreinOrthogonal (M a) (⨆ i ∈ t, M i) :=
  AreKreinOrthogonal.iSup_right fun _ ↦ AreKreinOrthogonal.iSup_right fun hi ↦
    horth (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))

/-- A finite family of pairwise Kreĭn-orthogonal regular subspaces has a regular supremum. -/
theorem isRegular_biSup_finset {ι : Type v} (s : Finset ι) {M : ι → Submodule ℂ H}
    (hreg : ∀ i ∈ s, IsRegular (M i))
    (horth : (s : Set ι).Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    IsRegular (⨆ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), M i) = ⊥ := by simp
    rw [hbot]; exact isRegular_bot
  | insert a t ha ih =>
    rw [Finset.iSup_insert]
    exact (hreg a (Finset.mem_insert_self a t)).sup_of_areKreinOrthogonal
      (ih (fun i hi ↦ hreg i (Finset.mem_insert_of_mem hi))
        (horth.mono fun _ hx ↦ Finset.mem_insert_of_mem hx))
      (areKreinOrthogonal_biSup_right ha horth)

/-- The Kreĭn projection onto `⨆ i ∈ s, M i` is the sum of the component Kreĭn projections. -/
theorem proj_biSup_finset {ι : Type v} (s : Finset ι) {M : ι → Submodule ℂ H}
    (hreg : ∀ i ∈ s, IsRegular (M i))
    (horth : (s : Set ι).Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    (isRegular_biSup_finset s hreg horth).proj = ∑ i ∈ s.attach, (hreg i.1 i.2).proj := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hreg_a := hreg a (Finset.mem_insert_self a t)
    have hreg_t : ∀ i ∈ t, IsRegular (M i) := fun i hi ↦ hreg i (Finset.mem_insert_of_mem hi)
    have horth_t := horth.mono fun _ hx ↦ Finset.mem_insert_of_mem hx
    have ht_reg := isRegular_biSup_finset t hreg_t horth_t
    have horth_at := areKreinOrthogonal_biSup_right ha horth
    have hsup_eq : ⨆ i ∈ insert a t, M i = M a ⊔ ⨆ i ∈ t, M i := Finset.iSup_insert a t M
    have hproj_eq : (isRegular_biSup_finset (insert a t) hreg horth).proj =
        hreg_a.proj + ht_reg.proj := by
      symm; rw [IsRegular.eq_proj_iff, hsup_eq]
      have h1 := hreg_a.proj_sup_of_areKreinOrthogonal ht_reg horth_at
      exact ⟨h1 ▸ (hreg_a.sup_of_areKreinOrthogonal ht_reg horth_at).proj_isKreinProj,
        h1 ▸ (hreg_a.sup_of_areKreinOrthogonal ht_reg horth_at).range_proj⟩
    rw [hproj_eq, ih hreg_t horth_t, Finset.attach_insert, Finset.sum_insert (by simp [ha]),
      Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h))]

/-- Any `Finset` of pairwise Kreĭn-orthogonal regular subspaces is `Finset.SupIndep`. -/
theorem supIndep_of_isRegular_pairwise_orthogonal {ι : Type v} (s : Finset ι)
    {M : ι → Submodule ℂ H} (hreg : ∀ i ∈ s, IsRegular (M i))
    (horth : (s : Set ι).Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    s.SupIndep M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Finset.supIndep_empty M
  | insert a t ha ih =>
    have hreg_a := hreg a (Finset.mem_insert_self a t)
    have horth_at : AreKreinOrthogonal (M a) (t.sup M) := by
      rw [Finset.sup_eq_iSup]; exact areKreinOrthogonal_biSup_right ha horth
    exact Finset.SupIndep.insert
      (ih (fun i hi ↦ hreg i (Finset.mem_insert_of_mem hi))
        (horth.mono fun _ hx ↦ Finset.mem_insert_of_mem hx))
      (horth_at.disjoint_of_isRegular_left hreg_a)

/-- Any family of pairwise Kreĭn-orthogonal regular subspaces (over an arbitrary index type) is
`iSupIndep`. -/
theorem iSupIndep_of_isRegular_pairwise_orthogonal {ι : Type v} {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    iSupIndep M :=
  iSupIndep_iff_supIndep.mpr fun s ↦
    supIndep_of_isRegular_pairwise_orthogonal s (fun i _ ↦ hreg i) (fun _ _ _ _ hij ↦ horth hij)

/-- Over a finite index type `[Finite ι]`, the supremum `⨆ i, M i` of pairwise Kreĭn-orthogonal
regular subspaces is regular. -/
theorem isRegular_iSup_of_finite {ι : Type v} [Finite ι] {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    IsRegular (⨆ i, M i) := by
  have _ := Fintype.ofFinite ι
  have h := isRegular_biSup_finset Finset.univ (fun i _ ↦ hreg i)
    (fun _ _ _ _ hij ↦ horth hij)
  simpa using h

/-- Over `[Fintype ι]`, the Kreĭn projection onto `⨆ i, M i` equals `∑ i, (hreg i).proj`. -/
theorem proj_iSup_of_fintype {ι : Type v} [Fintype ι] {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    (isRegular_iSup_of_finite hreg horth).proj = ∑ i, (hreg i).proj := by
  have h := proj_biSup_finset Finset.univ (fun i _ ↦ hreg i) (fun _ _ _ _ hij ↦ horth hij)
  have hsup : (⨆ i ∈ (Finset.univ : Finset ι), M i) = ⨆ i, M i := by simp
  have hproj : (isRegular_iSup_of_finite hreg horth).proj =
      (isRegular_biSup_finset Finset.univ (fun i _ ↦ hreg i)
        (fun _ _ _ _ hij ↦ horth hij)).proj := by
    apply ContinuousLinearMap.IsKreinProj.eq_of_range_eq
    · exact (isRegular_iSup_of_finite hreg horth).proj_isKreinProj
    · exact (isRegular_biSup_finset Finset.univ (fun i _ ↦ hreg i)
        (fun _ _ _ _ hij ↦ horth hij)).proj_isKreinProj
    · rw [(isRegular_iSup_of_finite hreg horth).range_proj,
        (isRegular_biSup_finset Finset.univ (fun i _ ↦ hreg i)
          (fun _ _ _ _ hij ↦ horth hij)).range_proj, hsup]
  rw [hproj, h, Finset.sum_attach_univ]

/-- Product Kreĭn space structure on a finite family `(i : ι) → G i` of complex Kreĭn spaces with
the product topology and inner product `∑ i, kreinInner (f i) (g i)`. -/
@[instance_reducible]
noncomputable instance instPi {ι : Type v} [Fintype ι] (G : ι → Type u)
    [∀ i, AddCommGroup (G i)] [∀ i, Module ℂ (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, KreinSpace (G i)] : KreinSpace (∀ i, G i) where
  kreinInner f g := ∑ i, kreinInner (f i) (g i)
  kreinInner_add_right f g h := by
    simp only [Pi.add_apply, kreinInner_add_right, Finset.sum_add_distrib]
  kreinInner_smul_right f g c := by
    simp only [Pi.smul_apply, kreinInner_smul_right, ← Finset.mul_sum]
  kreinInner_conj_symm f g := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ kreinInner_conj_symm (f i) (g i)
  exists_fundamentalSymmetry := by
    let A : ∀ i, AssocHilbert (G i) := fun i ↦ (nonempty_assocHilbert (G i)).some
    let K := PiLp 2 (fun i : ι ↦ (A i).Carrier)
    let pe := PiLp.continuousLinearEquiv 2 ℂ (fun i : ι ↦ (A i).Carrier)
    let e : (∀ i, G i) ≃L[ℂ] K :=
      (ContinuousLinearEquiv.piCongrRight fun i ↦ (A i).toCarrier).trans pe.symm
    let J_pi : (∀ i, (A i).Carrier) →L[ℂ] (∀ i, (A i).Carrier) :=
      ContinuousLinearMap.pi fun i ↦ (A i).symmetryCLM.comp (ContinuousLinearMap.proj i)
    let J : K →L[ℂ] K :=
      pe.symm.toContinuousLinearMap.comp (J_pi.comp pe.toContinuousLinearMap)
    have hJapply (u : K) (i : ι) : J u i = (A i).symmetryCLM (u i) := rfl
    have hJsa : IsSelfAdjoint J := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
      change ⟪J u, v⟫_ℂ = ⟪u, J v⟫_ℂ
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hJapply, hJapply]; exact (A i).isSelfAdjoint_symmetryCLM.isSymmetric (u i) (v i)
    have hJsq : J.comp J = 1 := by
      ext u i
      have h1 : J (J u) i = (A i).symmetryCLM ((A i).symmetryCLM (u i)) := rfl
      change (J (J u) i).val = (u i).val
      have h2 : (A i).symmetryCLM ((A i).symmetryCLM (u i)) =
          ((A i).symmetryCLM.comp (A i).symmetryCLM) (u i) := rfl
      rw [h1, h2, (A i).symmetryCLM_comp_self]; rfl
    let k' := ofCLESymmetry e J hJsa hJsq
    obtain ⟨n, ip, hc, ht, Jv, hJvsq, hJvsa, hJvk⟩ := k'.exists_fundamentalSymmetry
    refine ⟨n, ip, hc, ht, Jv, hJvsq, hJvsa, fun f g ↦ ?_⟩
    rw [← hJvk f g, ofCLESymmetry_kreinInner e J hJsa hJsq f g, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hJapply]; exact (A i).kreinInner_eq_inner_symmetryCLM (f i) (g i)

@[simp, grind =] theorem pi_kreinInner {ι : Type v} [Fintype ι] {G : ι → Type u}
    [∀ i, AddCommGroup (G i)] [∀ i, Module ℂ (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, KreinSpace (G i)] (f g : ∀ i, G i) :
    kreinInner f g = ∑ i, kreinInner (f i) (g i) := by
  rfl

private lemma finset_sum_clm_apply {κ : Type*} {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] (s : Finset κ) (T : κ → E →L[ℂ] F)
    (x : E) : (∑ i ∈ s, T i) x = ∑ i ∈ s, T i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Canonical continuous linear equivalence `(∀ i : ι, M i) ≃L[ℂ] ↥(⨆ i, M i)` sending `f` to
`∑ i, (f i : H)`, with inverse given coordinatewise by the Kreĭn projections `(hreg i).proj`. -/
noncomputable def orthogonalSumEquivOfFintype {ι : Type v} [Fintype ι] {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    (∀ i, M i) ≃L[ℂ] ↥(⨆ i, M i) :=
  let fwd_clm : (∀ i, M i) →L[ℂ] H := ∑ i : ι, (M i).subtypeL.comp (ContinuousLinearMap.proj i)
  have hfwd_apply (f : ∀ i, M i) : fwd_clm f = ∑ i, (f i : H) :=
    finset_sum_clm_apply Finset.univ _ f
  let fwd : (∀ i, M i) →L[ℂ] ↥(⨆ i, M i) :=
    fwd_clm.codRestrict (⨆ i, M i) fun f ↦ by
      rw [hfwd_apply]; exact sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem i (f i).2
  let bwd : ↥(⨆ i, M i) →L[ℂ] (∀ i, M i) :=
    ContinuousLinearMap.pi fun i ↦
      ((hreg i).proj.comp (⨆ j, M j).subtypeL).codRestrict (M i) fun x ↦
        (hreg i).proj_apply_mem (x : H)
  have hleft : Function.LeftInverse bwd fwd := fun f ↦ by
    classical
    ext j
    change (hreg j).proj (fwd_clm f) = (f j : H)
    rw [hfwd_apply, map_sum, Finset.sum_eq_single j
      (fun i _ hij ↦ (hreg j).proj_eq_zero_of_mem_kreinOrthogonal
        (areKreinOrthogonal_iff_le_kreinOrthogonal.mp (horth hij).symm (f i).2))
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    exact (hreg j).proj_eq_self_of_mem (f j).2
  have hright : Function.RightInverse bwd fwd := fun x ↦ by
    ext; change fwd_clm (bwd x) = (x : H)
    rw [hfwd_apply]
    have hsum : ∑ i, (hreg i).proj (x : H) = (∑ i, (hreg i).proj) (x : H) :=
      (finset_sum_clm_apply Finset.univ _ (x : H)).symm
    change ∑ i, (hreg i).proj (x : H) = (x : H)
    rw [hsum, ← proj_iSup_of_fintype hreg horth]
    exact (isRegular_iSup_of_finite hreg horth).proj_eq_self_of_mem x.2
  { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright
    map_add' := fwd.map_add, map_smul' := fwd.map_smul
    continuous_toFun := fwd.continuous, continuous_invFun := bwd.continuous }

theorem orthogonalSumEquivOfFintype_def {ι : Type v} [Fintype ι] {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) (f : ∀ i, M i) :
    ((orthogonalSumEquivOfFintype hreg horth f : ↥(⨆ i, M i)) : H) = ∑ i, (f i : H) := by
  dsimp [orthogonalSumEquivOfFintype]; exact finset_sum_clm_apply Finset.univ _ f

@[simp, grind =] theorem coe_orthogonalSumEquivOfFintype_apply {ι : Type v} [Fintype ι]
    {M : ι → Submodule ℂ H} (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) (f : ∀ i, M i) :
    ((orthogonalSumEquivOfFintype hreg horth f : ↥(⨆ i, M i)) : H) = ∑ i, (f i : H) :=
  orthogonalSumEquivOfFintype_def hreg horth f

@[simp, grind =] theorem coe_orthogonalSumEquivOfFintype_symm_apply {ι : Type v} [Fintype ι]
    {M : ι → Submodule ℂ H} (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j)))
    (x : ↥(⨆ i, M i)) (i : ι) :
    ((orthogonalSumEquivOfFintype hreg horth).symm x i : H) = (hreg i).proj (x : H) := by
  dsimp [orthogonalSumEquivOfFintype]; rfl

/-- `orthogonalSumEquivOfFintype` is a Kreĭn space isomorphism from `∀ i, M i` onto `↥(⨆ i, M i)`.
-/
theorem isKreinIso_orthogonalSumEquivOfFintype {ι : Type v} [Fintype ι] {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    let _ : ∀ i, KreinSpace (M i) := fun i ↦ (hreg i).kreinSpace
    let _ : KreinSpace ↥(⨆ i, M i) := (isRegular_iSup_of_finite hreg horth).kreinSpace
    ContinuousLinearEquiv.IsKreinIso (orthogonalSumEquivOfFintype hreg horth) := by
  let _ : ∀ i, KreinSpace (M i) := fun i ↦ (hreg i).kreinSpace
  let _ : KreinSpace ↥(⨆ i, M i) := (isRegular_iSup_of_finite hreg horth).kreinSpace
  rw [ContinuousLinearEquiv.isKreinIso_iff]
  intro f g
  rw [(isRegular_iSup_of_finite hreg horth).kreinSpace_kreinInner, pi_kreinInner,
    coe_orthogonalSumEquivOfFintype_apply, coe_orthogonalSumEquivOfFintype_apply,
    kreinInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kreinInner_sum_right, (hreg i).kreinSpace_kreinInner]
  exact Finset.sum_eq_single i
    (fun j _ hji ↦ areKreinOrthogonal_iff.mp (horth (Ne.symm hji)) _ (f i).2 _ (g j).2)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)

end FiniteOrthogonalSums

end KreinSpace


/-! ### 2. Infinite Orthogonal Sums of Regular Subspaces -/

namespace ContinuousLinearMap

section InfiniteOrthogonalProj

variable {ι : Type v} {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [KreinSpace H]

/-- If `(E i)` is a family of pairwise orthogonal Kreĭn projections converging unconditionally in
the strong operator topology to `P`, then `P` is a Kreĭn projection satisfying `E j ∘ P = E j`
and `P ∘ E j = E j` for every `j`. -/
theorem IsKreinProj.of_hasSum_pairwise_orthogonal {E : ι → H →L[ℂ] H} {P : H →L[ℂ] H}
    (hproj : ∀ i, IsKreinProj (E i)) (horth : Pairwise (fun i j ↦ (E i).comp (E j) = 0))
    (hsum : ∀ x : H, HasSum (fun i ↦ E i x) (P x)) :
    IsKreinProj P ∧ ∀ j, (E j).comp P = E j ∧ P.comp (E j) = E j := by
  classical
  have hsa : IsKreinSelfAdjoint P := by
    rw [isKreinSelfAdjoint_iff_kreinInner]; intro x y
    let l1 : H →+ ℂ :=
      { toFun := fun u ↦ kreinInner u y, map_zero' := kreinInner_zero_left y
        map_add' := fun u v ↦ kreinInner_add_left u v y }
    let r1 : H →+ ℂ :=
      { toFun := fun v ↦ kreinInner x v, map_zero' := kreinInner_zero_right x
        map_add' := fun u v ↦ kreinInner_add_right x u v }
    have hl : HasSum (fun i ↦ kreinInner (E i x) y) (kreinInner (P x) y) :=
      (hsum x).map l1 (continuous_kreinInner.comp (continuous_id.prodMk continuous_const))
    have hr : HasSum (fun i ↦ kreinInner x (E i y)) (kreinInner x (P y)) :=
      (hsum y).map r1 (continuous_kreinInner.comp (continuous_const.prodMk continuous_id))
    have hfun : (fun i ↦ kreinInner (E i x) y) = fun i ↦ kreinInner x (E i y) :=
      funext fun i ↦ (hproj i).isKreinSelfAdjoint.kreinInner_eq x y
    rw [hfun] at hl; exact hl.unique hr
  have hcomp (j : ι) : (E j).comp P = E j ∧ P.comp (E j) = E j := by
    have hEj : (E j).comp P = E j := by
      ext x
      have h1 : HasSum (fun i ↦ E j (E i x)) (E j (P x)) :=
        (hsum x).map (E j).toLinearMap.toAddMonoidHom (E j).continuous
      have hsingle : HasSum (fun i ↦ E j (E i x)) (E j x) := by
        refine (hasSum_ite_eq j (E j x)).congr_fun fun i ↦ ?_
        split_ifs with hij
        · subst hij; exact IsIdempotentElem.apply_idem (hproj i).isIdempotentElem x
        · exact DFunLike.congr_fun (horth (Ne.symm hij)) x
      exact h1.unique hsingle
    have hPEj : P.comp (E j) = E j := by
      have hadj := congrArg kreinAdjoint hEj
      rwa [kreinAdjoint_comp, (hproj j).isKreinSelfAdjoint.kreinAdjoint_eq,
        hsa.kreinAdjoint_eq] at hadj
    exact ⟨hEj, hPEj⟩
  have hidem : IsIdempotentElem P := by
    rw [isIdempotentElem_iff]; ext x; change P (P x) = P x
    have h1 : HasSum (fun i ↦ P (E i x)) (P (P x)) :=
      (hsum x).map P.toLinearMap.toAddMonoidHom P.continuous
    have hfun : (fun i ↦ P (E i x)) = fun i ↦ E i x :=
      funext fun i ↦ DFunLike.congr_fun (hcomp i).2 x
    rw [hfun] at h1; exact h1.unique (hsum x)
  exact ⟨isKreinProj_iff.mpr ⟨hidem, hsa⟩, hcomp⟩

end InfiniteOrthogonalProj

end ContinuousLinearMap

namespace KreinSpace

section InfiniteOrthogonalSums

variable {ι : Type v} {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [KreinSpace H]

/-- If the Kreĭn projections `(hreg i).proj` of pairwise Kreĭn-orthogonal regular subspaces
converge pointwise in the strong operator topology to `P`, then `P` is the Kreĭn projection
onto `(⨆ i, M i).topologicalClosure` with kernel `⨅ i, Submodule.kreinOrthogonal (M i)`. -/
theorem isKreinProj_and_range_ker_of_hasSum_proj {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j)))
    {P : H →L[ℂ] H} (hsum : ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (P x)) :
    ContinuousLinearMap.IsKreinProj P ∧
      LinearMap.range P.toLinearMap = (⨆ i, M i).topologicalClosure ∧
      LinearMap.ker P.toLinearMap = ⨅ i, Submodule.kreinOrthogonal (M i) := by
  have horthE : Pairwise (fun i j ↦ (hreg i).proj.comp (hreg j).proj = 0) :=
    fun _ _ hij ↦ (hreg _).proj_comp_proj_of_areKreinOrthogonal (hreg _) (horth hij)
  obtain ⟨hP, hcomp⟩ := ContinuousLinearMap.IsKreinProj.of_hasSum_pairwise_orthogonal
    (fun i ↦ (hreg i).proj_isKreinProj) horthE hsum
  have hker : LinearMap.ker P.toLinearMap = ⨅ i, Submodule.kreinOrthogonal (M i) := by
    ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, _root_.Submodule.mem_iInf]
    refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
    · rw [← (hreg i).proj_eq_zero_iff]
      have h1 : (hreg i).proj (P x) = (hreg i).proj x := DFunLike.congr_fun (hcomp i).1 x
      rw [hx, map_zero] at h1; exact h1.symm
    · have h0 : HasSum (fun i ↦ (hreg i).proj x) 0 := by
        have : (fun i ↦ (hreg i).proj x) = fun _ ↦ 0 :=
          funext fun i ↦ (hreg i).proj_eq_zero_of_mem_kreinOrthogonal (hx i)
        rw [this]; exact hasSum_zero
      exact (hsum x).unique h0
  have hrange : LinearMap.range P.toLinearMap = (⨆ i, M i).topologicalClosure := by
    have h1 := congrArg Submodule.kreinOrthogonal hker
    rw [hP.ker_eq_kreinOrthogonal_range,
      Submodule.kreinOrthogonal_kreinOrthogonal_eq_self hP.isClosed_range,
      ← Submodule.kreinOrthogonal_iSup, Submodule.kreinOrthogonal_kreinOrthogonal] at h1
    exact h1
  exact ⟨hP, hrange, hker⟩

private lemma exists_lift_and_sum_of_opNorm_le {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i)) (A : AssocHilbert H) {C : ℝ}
    (hC : ∀ s : Finset ι, A.opNorm (∑ i ∈ s, (hreg i).proj) ≤ C) :
    ∃ (L : H →L[ℂ] KreinPow ι H) (S : KreinPow ι H →L[ℂ] H),
      (∀ x i, L x i = (hreg i).proj x) ∧
      ∀ x, HasSum (fun i ↦ (hreg i).proj x) (S (L x)) := by
  let E : ι → H →L[ℂ] H := fun i ↦ (hreg i).proj
  have h0C : 0 ≤ C := (A.opNorm_nonneg _).trans (hC ∅)
  have hsq (x : H) : Summable (fun i ↦ A.norm (E i x) ^ 2) ∧
      ∑' i, A.norm (E i x) ^ 2 ≤ (2 * C) ^ 2 * A.norm x ^ 2 := by
    obtain ⟨hs, hb⟩ := A.summable_norm_sq_of_opNorm_sum_le E hC x
    have h4 : 4 * C ^ 2 * A.norm x ^ 2 = (2 * C) ^ 2 * A.norm x ^ 2 := by ring
    exact ⟨hs, hb.trans h4.le⟩
  let L : H →L[ℂ] KreinPow ι H :=
    KreinPow.liftCol E A (by positivity) (fun x ↦ (hsq x).1) (fun x ↦ (hsq x).2)
  obtain ⟨S, _, hS⟩ := A.exists_clm_hasSum_of_opNorm_sum_le E hC
  refine ⟨L, S, fun x i ↦ KreinPow.liftCol_apply E A _ _ _ x i, fun x ↦ ?_⟩
  refine (hS (L x)).congr_fun fun i ↦ ?_
  rw [KreinPow.liftCol_apply E A _ _ _ x i]; exact ((hreg i).proj_idem x).symm

/-- **(B2_exists) → (B3)**: Uniform operator-norm boundedness of finite partial sums of Kreĭn
projections implies unconditional strong-operator convergence. -/
theorem hasSum_proj_of_opNorm_sum_le {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (A : AssocHilbert H) {C : ℝ} (hC : ∀ s : Finset ι, A.opNorm (∑ i ∈ s, (hreg i).proj) ≤ C) :
    ∃ P : H →L[ℂ] H, ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (P x) := by
  obtain ⟨L, S, _, hSL⟩ := exists_lift_and_sum_of_opNorm_le hreg A hC
  exact ⟨S.comp L, hSL⟩

/-- **(B3) → (B4)**: Pointwise Moore–Smith convergence of Kreĭn projections implies similarity
(in the same universe `Type u`) to pairwise orthogonal self-adjoint projections on a Hilbert
space. -/
theorem hilbertSimilarity_of_hasSum_proj {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j)))
    {P : H →L[ℂ] H} (hsum : ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (P x)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (F : ι → K →L[ℂ] K) (X : H ≃L[ℂ] K),
      (∀ i, IsStarProjection (F i)) ∧ Pairwise (fun i j ↦ (F i).comp (F j) = 0) ∧
        ∀ i, (hreg i).proj =
          X.symm.toContinuousLinearMap.comp ((F i).comp X.toContinuousLinearMap) := by
  classical
  let E : ι → H →L[ℂ] H := fun i ↦ (hreg i).proj
  obtain ⟨_, hcomp⟩ := ContinuousLinearMap.IsKreinProj.of_hasSum_pairwise_orthogonal
    (fun i ↦ (hreg i).proj_isKreinProj)
    (fun _ _ hij ↦ (hreg _).proj_comp_proj_of_areKreinOrthogonal (hreg _) (horth hij)) hsum
  obtain ⟨A⟩ := nonempty_assocHilbert H
  obtain ⟨C, _, hC⟩ := A.exists_opNorm_finset_sum_le_of_hasSum E fun x ↦ ⟨P x, hsum x⟩
  obtain ⟨L, S, hLapply, hSL⟩ := exists_lift_and_sum_of_opNorm_le hreg A hC
  let Apow : AssocHilbert (KreinPow ι H) := @AssocHilbert.pow ι H _ _ _ _ A
  let Q := ContinuousLinearMap.id ℂ H - P
  let W := WithLp 2 (A.Carrier × Apow.Carrier)
  let pe := WithLp.prodContinuousLinearEquiv 2 ℂ A.Carrier Apow.Carrier
  let Ψ : H →L[ℂ] W := pe.symm.toContinuousLinearMap.comp
    ((A.toCarrier.toContinuousLinearMap.comp Q).prod
      (Apow.toCarrier.toContinuousLinearMap.comp L))
  let Φinv : W →L[ℂ] H :=
    (A.toCarrier.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℂ A.Carrier Apow.Carrier).comp pe.toContinuousLinearMap)) +
    (S.comp (Apow.toCarrier.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℂ A.Carrier Apow.Carrier).comp pe.toContinuousLinearMap)))
  have hleft (x : H) : Φinv (Ψ x) = x := by
    have hSLx : S (L x) = P x := (hSL x).unique (hsum x)
    simp only [Φinv, Ψ, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, pe.apply_symm_apply, A.toCarrier.symm_apply_apply,
      Apow.toCarrier.symm_apply_apply, hSLx]
    change (x - P x) + P x = x; exact sub_add_cancel x (P x)
  have hΨinj : Function.Injective Ψ := fun x y hxy ↦ by rw [← hleft x, ← hleft y, hxy]
  let : AddCommGroup (HilbertCopy H) :=
    { add := fun a b ↦ ⟨a.val + b.val⟩, zero := ⟨0⟩, neg := fun a ↦ ⟨-a.val⟩
      sub := fun a b ↦ ⟨a.val - b.val⟩
      nsmul := fun n a ↦ ⟨n • a.val⟩, zsmul := fun n a ↦ ⟨n • a.val⟩
      add_assoc := fun _ _ _ ↦ congrArg HilbertCopy.of (add_assoc _ _ _)
      zero_add := fun _ ↦ congrArg HilbertCopy.of (zero_add _)
      add_zero := fun _ ↦ congrArg HilbertCopy.of (add_zero _)
      nsmul_zero := fun _ ↦ congrArg HilbertCopy.of (zero_nsmul _)
      nsmul_succ := fun _ _ ↦ congrArg HilbertCopy.of (succ_nsmul _ _)
      zsmul_zero' := fun _ ↦ congrArg HilbertCopy.of (zero_zsmul _)
      zsmul_succ' := fun n _ ↦ congrArg HilbertCopy.of (SubNegMonoid.zsmul_succ' n _)
      zsmul_neg' := fun n _ ↦ congrArg HilbertCopy.of (SubNegMonoid.zsmul_neg' n _)
      neg_add_cancel := fun _ ↦ congrArg HilbertCopy.of (neg_add_cancel _)
      add_comm := fun _ _ ↦ congrArg HilbertCopy.of (add_comm _ _)
      sub_eq_add_neg := fun _ _ ↦ congrArg HilbertCopy.of (sub_eq_add_neg _ _) }
  let : Module ℂ (HilbertCopy H) :=
    { smul := fun c a ↦ ⟨c • a.val⟩
      one_smul := fun _ ↦ congrArg HilbertCopy.of (one_smul _ _)
      mul_smul := fun _ _ _ ↦ congrArg HilbertCopy.of (mul_smul _ _ _)
      smul_zero := fun _ ↦ congrArg HilbertCopy.of (smul_zero _)
      smul_add := fun _ _ _ ↦ congrArg HilbertCopy.of (smul_add _ _ _)
      add_smul := fun _ _ _ ↦ congrArg HilbertCopy.of (add_smul _ _ _)
      zero_smul := fun _ ↦ congrArg HilbertCopy.of (zero_smul _ _) }
  let : NormedAddCommGroup (HilbertCopy H) :=
    { norm := fun a ↦ ‖Ψ a.val‖
      dist := fun a b ↦ dist (Ψ a.val) (Ψ b.val)
      dist_self := fun a ↦ dist_self (Ψ a.val)
      dist_comm := fun a b ↦ dist_comm (Ψ a.val) (Ψ b.val)
      dist_triangle := fun a b c ↦ dist_triangle (Ψ a.val) (Ψ b.val) (Ψ c.val)
      eq_of_dist_eq_zero := fun h ↦ congrArg HilbertCopy.of (hΨinj (eq_of_dist_eq_zero h))
      dist_eq := fun a b ↦ by
        change dist (Ψ a.val) (Ψ b.val) = ‖Ψ (-a.val + b.val)‖
        rw [map_add, map_neg, neg_add_eq_sub, dist_eq_norm, norm_sub_rev] }
  let : InnerProductSpace ℂ (HilbertCopy H) :=
    { inner := fun a b ↦ ⟪Ψ a.val, Ψ b.val⟫_ℂ
      norm_smul_le := fun c a ↦ by
        change ‖Ψ (c • a.val)‖ ≤ ‖c‖ * ‖Ψ a.val‖; rw [map_smul, norm_smul]
      norm_sq_eq_re_inner := fun a ↦ InnerProductSpace.norm_sq_eq_re_inner (Ψ a.val)
      conj_inner_symm := fun a b ↦ inner_conj_symm (Ψ a.val) (Ψ b.val)
      add_left := fun a b c ↦ by
        change ⟪Ψ (a.val + b.val), Ψ c.val⟫_ℂ = ⟪Ψ a.val, Ψ c.val⟫_ℂ + ⟪Ψ b.val, Ψ c.val⟫_ℂ
        rw [map_add, inner_add_left]
      smul_left := fun a b c ↦ by
        change ⟪Ψ (c • a.val), Ψ b.val⟫_ℂ = starRingEnd ℂ c * ⟪Ψ a.val, Ψ b.val⟫_ℂ
        rw [map_smul, inner_smul_left] }
  let ΨA : A.Carrier →L[ℂ] W := Ψ.comp A.toCarrier.symm.toContinuousLinearMap
  let ΦA : W →L[ℂ] A.Carrier := A.toCarrier.toContinuousLinearMap.comp Φinv
  have hupper (x : H) : ‖Ψ x‖ ≤ (‖ΨA‖ + 1) * A.norm x := by
    have h1 : ΨA (A.toCarrier x) = Ψ x := by
      change Ψ (A.toCarrier.symm (A.toCarrier x)) = Ψ x; rw [A.toCarrier.symm_apply_apply]
    rw [← h1, A.norm_def]
    exact (ΨA.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hlower (x : H) : A.norm x ≤ (‖ΦA‖ + 1) * ‖Ψ x‖ := by
    have hx : A.toCarrier x = ΦA (Ψ x) := by
      change A.toCarrier x = A.toCarrier (Φinv (Ψ x)); rw [hleft]
    rw [A.norm_def, hx]
    exact (ΦA.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  let ue : HilbertCopy H ≃ᵤ A.Carrier :=
    { toFun := fun a ↦ A.toCarrier a.val, invFun := fun u ↦ ⟨A.toCarrier.symm u⟩
      left_inv := fun a ↦ congrArg HilbertCopy.of (A.toCarrier.symm_apply_apply a.val)
      right_inv := fun u ↦ A.toCarrier.apply_symm_apply u
      uniformContinuous_toFun := Metric.uniformContinuous_iff.mpr fun ε hε ↦
        ⟨ε / (‖ΦA‖ + 1), by positivity, fun a b hab ↦ by
          rw [dist_eq_norm, ← map_sub]
          change dist (Ψ a.val) (Ψ b.val) < _ at hab
          rw [dist_eq_norm, ← map_sub] at hab
          have hmul := mul_lt_mul_of_pos_left hab (by positivity : (0 : ℝ) < ‖ΦA‖ + 1)
          rw [mul_div_cancel₀ _ (by positivity : ‖ΦA‖ + 1 ≠ 0)] at hmul
          rw [← A.norm_def]
          exact (hlower _).trans_lt hmul⟩
      uniformContinuous_invFun := Metric.uniformContinuous_iff.mpr fun ε hε ↦
        ⟨ε / (‖ΨA‖ + 1), by positivity, fun u v huv ↦ by
          change dist (Ψ (A.toCarrier.symm u)) (Ψ (A.toCarrier.symm v)) < ε
          rw [dist_eq_norm, ← map_sub]
          have hd2 : A.norm (A.toCarrier.symm u - A.toCarrier.symm v) = dist u v := by
            rw [dist_eq_norm, A.norm_def, map_sub, A.toCarrier.apply_symm_apply,
              A.toCarrier.apply_symm_apply]
          have hmul := mul_lt_mul_of_pos_left huv (by positivity : (0 : ℝ) < ‖ΨA‖ + 1)
          rw [mul_div_cancel₀ _ (by positivity : ‖ΨA‖ + 1 ≠ 0), ← hd2] at hmul
          exact (hupper _).trans_lt hmul⟩ }
  have : CompleteSpace (HilbertCopy H) :=
    (UniformEquiv.completeSpace_iff ue).mpr inferInstance
  let X : H ≃L[ℂ] HilbertCopy H :=
    { toFun := HilbertCopy.of, invFun := HilbertCopy.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by
        rw [continuous_iff_continuousAt]; intro x
        exact Metric.tendsto_nhds.mpr fun ε hε ↦
          ((continuous_dist.comp
            (Ψ.continuous.prodMk continuous_const)).continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (by simpa using hε)))
      continuous_invFun := by
        have hfun : (HilbertCopy.val : HilbertCopy H → H) = A.toCarrier.symm ∘ ue :=
          funext fun a ↦ (A.toCarrier.symm_apply_apply a.val).symm
        rw [hfun]
        exact A.toCarrier.symm.continuous.comp ue.continuous }
  let F : ι → HilbertCopy H →L[ℂ] HilbertCopy H := fun k ↦
    X.toContinuousLinearMap.comp ((E k).comp X.symm.toContinuousLinearMap)
  have hF_star (k : ι) : IsStarProjection (F k) := by
    refine ⟨?_, ?_⟩
    · rw [isIdempotentElem_iff]; ext a; apply congrArg HilbertCopy.of
      change E k (E k a.val) = E k a.val; exact (hreg k).proj_idem a.val
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro a b
      change ⟪Ψ (E k a.val), Ψ b.val⟫_ℂ = ⟪Ψ a.val, Ψ (E k b.val)⟫_ℂ
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      have hQEk (z : H) : Q (E k z) = 0 := by
        change E k z - P (E k z) = 0
        have : P (E k z) = E k z := DFunLike.congr_fun (hcomp k).2 z; rw [this, sub_self]
      have hLEk (z : H) (i : ι) : L (E k z) i = if i = k then E k z else 0 := by
        rw [hLapply]; split_ifs with hik
        · subst hik; exact (hreg i).proj_idem z
        · exact DFunLike.congr_fun
            ((hreg i).proj_comp_proj_of_areKreinOrthogonal (hreg k) (horth hik)) z
      have hinner_L (u v : H) :
          ⟪Apow.toCarrier (L (E k u)), Apow.toCarrier (L v)⟫_ℂ = A.inner (E k u) (E k v) := by
        rw [← Apow.inner_def, A.pow_inner_eq_tsum, tsum_eq_single k]
        · rw [hLapply v k, hLEk]; split_ifs with h
          · rfl
          · exact absurd rfl h
        · intro i hik; rw [hLEk]; split_ifs with h
          · exact absurd h hik
          · rw [A.inner_zero_left]
      have hinner_R (u v : H) :
          ⟪Apow.toCarrier (L u), Apow.toCarrier (L (E k v))⟫_ℂ = A.inner (E k u) (E k v) := by
        rw [← Apow.inner_def, A.pow_inner_eq_tsum, tsum_eq_single k]
        · rw [hLapply u k, hLEk]; split_ifs with h
          · rfl
          · exact absurd rfl h
        · intro i hik; rw [hLEk]; split_ifs with h
          · exact absurd h hik
          · rw [A.inner_zero_right]
      change ⟪A.toCarrier (Q (E k a.val)), A.toCarrier (Q b.val)⟫_ℂ +
          ⟪Apow.toCarrier (L (E k a.val)), Apow.toCarrier (L b.val)⟫_ℂ =
        ⟪A.toCarrier (Q a.val), A.toCarrier (Q (E k b.val))⟫_ℂ +
          ⟪Apow.toCarrier (L a.val), Apow.toCarrier (L (E k b.val))⟫_ℂ
      rw [hQEk a.val, hQEk b.val, map_zero, _root_.inner_zero_left, inner_zero_right,
        zero_add, zero_add, hinner_L a.val b.val, hinner_R a.val b.val]
  have hForth : Pairwise (fun i j ↦ (F i).comp (F j) = 0) := by
    intro i j hij; ext a; apply congrArg HilbertCopy.of; change E i (E j a.val) = 0
    exact DFunLike.congr_fun
      ((hreg i).proj_comp_proj_of_areKreinOrthogonal (hreg j) (horth hij)) a.val
  exact ⟨HilbertCopy H, inferInstance, inferInstance, inferInstance, F, X, hF_star, hForth,
    fun _ ↦ rfl⟩

/-- **(B4) → (B2_forall)**: Similarity to pairwise orthogonal star projections implies uniform
operator-norm bounds for every associated Hilbert structure. -/
theorem opNorm_sum_le_of_hilbertSimilarity {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (F : ι → K →L[ℂ] K) (X : H ≃L[ℂ] K)
    (hstar : ∀ i, IsStarProjection (F i)) (horth : Pairwise (fun i j ↦ (F i).comp (F j) = 0))
    (hconj : ∀ i, (hreg i).proj =
      X.symm.toContinuousLinearMap.comp ((F i).comp X.toContinuousLinearMap))
    (A : AssocHilbert H) :
    ∃ C > 0, ∀ s : Finset ι, A.opNorm (∑ i ∈ s, (hreg i).proj) ≤ C := by
  classical
  let Y : A.Carrier ≃L[ℂ] K := A.toCarrier.symm.trans X
  have hnorm_star (Q : K →L[ℂ] K) (hQ : IsStarProjection Q) : ‖Q‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun v ↦ ?_
    rw [one_mul]; by_cases hv : Q v = 0
    · simp [hv]
    · have hQpos : 0 < ‖Q v‖ := norm_pos_iff.mpr hv
      have hQsa : Q.adjoint = Q := ContinuousLinearMap.isSelfAdjoint_iff'.mp hQ.isSelfAdjoint
      have hQidem : Q (Q v) = Q v :=
        ContinuousLinearMap.IsIdempotentElem.apply_idem hQ.isIdempotentElem v
      have hsq : ‖Q v‖ ^ 2 ≤ ‖Q v‖ * ‖v‖ := by
        calc ‖Q v‖ ^ 2 = (⟪Q v, Q v⟫_ℂ).re := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (Q v)
          _ = (⟪Q.adjoint (Q v), v⟫_ℂ).re := by rw [ContinuousLinearMap.adjoint_inner_left]
          _ = (⟪Q v, v⟫_ℂ).re := by rw [hQsa, hQidem]
          _ ≤ ‖⟪Q v, v⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖Q v‖ * ‖v‖ := norm_inner_le_norm (Q v) v
      nlinarith
  have hsum_star (s : Finset ι) : IsStarProjection (∑ i ∈ s, F i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨IsIdempotentElem.zero,
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ by simp⟩
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have hat : (F a).comp (∑ i ∈ t, F i) = 0 := by
        ext v; simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum, zero_apply]
        exact Finset.sum_eq_zero fun i hi ↦
          DFunLike.congr_fun (horth (fun h : a = i ↦ ha (h ▸ hi))) v
      have hta : (∑ i ∈ t, F i).comp (F a) = 0 := by
        ext v; simp only [ContinuousLinearMap.comp_apply, sum_apply, zero_apply]
        exact Finset.sum_eq_zero fun i hi ↦
          DFunLike.congr_fun (horth (fun h : i = a ↦ ha (h ▸ hi))) v
      refine ⟨?_, (hstar a).isSelfAdjoint.add ih.isSelfAdjoint⟩
      change (F a + ∑ i ∈ t, F i).comp (F a + ∑ i ∈ t, F i) = F a + ∑ i ∈ t, F i
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
        ContinuousLinearMap.add_comp,
        ContinuousLinearMap.IsIdempotentElem.comp_self (hstar a).isIdempotentElem, hat, hta,
        ContinuousLinearMap.IsIdempotentElem.comp_self ih.isIdempotentElem, add_zero, zero_add]
  let C₀ := ‖Y.symm.toContinuousLinearMap‖ * ‖Y.toContinuousLinearMap‖ + 1
  refine ⟨C₀, by positivity, fun s ↦ ?_⟩
  have hrep : A.conjCLM (∑ i ∈ s, (hreg i).proj) =
      Y.symm.toContinuousLinearMap.comp ((∑ i ∈ s, F i).comp Y.toContinuousLinearMap) := by
    ext u
    simp only [AssocHilbert.conjCLM_apply, sum_apply, hconj, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Y, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
      AssocHilbert.toCarrier_symm_apply, map_sum]
  rw [A.opNorm_def, hrep]
  calc ‖Y.symm.toContinuousLinearMap.comp ((∑ i ∈ s, F i).comp Y.toContinuousLinearMap)‖
      ≤ ‖Y.symm.toContinuousLinearMap‖ * ‖(∑ i ∈ s, F i).comp Y.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Y.symm.toContinuousLinearMap‖ * (‖∑ i ∈ s, F i‖ * ‖Y.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖Y.symm.toContinuousLinearMap‖ * (1 * ‖Y.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hnorm_star _ (hsum_star s)) (norm_nonneg _))
          (norm_nonneg _)
    _ ≤ C₀ := by simp only [C₀]; linarith

/-- Global square-summability `∀ f : H, IsSquareSummable (fun i ↦ (hreg i).proj f)` implies
pointwise Moore–Smith convergence of `(hreg i).proj`. -/
theorem hasSum_proj_of_forall_isSquareSummable {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (hsq : ∀ f : H, IsSquareSummable (fun i ↦ (hreg i).proj f)) :
    ∃ P : H →L[ℂ] H, ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (P x) := by
  obtain ⟨A⟩ := nonempty_assocHilbert H
  let E : ι → H →L[ℂ] H := fun i ↦ (hreg i).proj
  let Φ_lin : A.Carrier →ₗ[ℂ] lp (fun _ : ι ↦ A.Carrier) 2 :=
    { toFun := fun u ↦
        ⟨fun i ↦ A.toCarrier (E i u.val),
          (A.memℓp_toCarrier_iff (x := fun i ↦ E i u.val)).mpr (hsq u.val)⟩
      map_add' := fun u v ↦ Subtype.ext (funext fun i ↦ by
        change A.toCarrier (E i (u.val + v.val)) =
          A.toCarrier (E i u.val) + A.toCarrier (E i v.val)
        rw [map_add, map_add])
      map_smul' := fun c u ↦ Subtype.ext (funext fun i ↦ by
        change A.toCarrier (E i (c • u.val)) = c • A.toCarrier (E i u.val)
        rw [map_smul, map_smul]) }
  have hΦ_cont : Continuous Φ_lin := by
    refine Φ_lin.continuous_of_seq_closed_graph fun u x g hux hug ↦ ?_
    ext i
    have h1 : Tendsto (fun n ↦ (Φ_lin (u n)) i) atTop (𝓝 (g i)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hug ⊢
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hug
      have hp : (2 : ENNReal) ≠ 0 := by norm_num
      exact lp.norm_apply_le_norm hp (Φ_lin (u n) - g) i
    have h2 : Tendsto (fun n ↦ (Φ_lin (u n)) i) atTop (𝓝 ((Φ_lin x) i)) := by
      have h2' : Tendsto (fun n ↦ A.toCarrier (E i (A.toCarrier.symm (u n)))) atTop
          (𝓝 (A.toCarrier (E i (A.toCarrier.symm x)))) :=
        (A.toCarrier.continuous.comp ((E i).continuous.comp
          A.toCarrier.symm.continuous)).continuousAt.tendsto.comp hux
      simp_rw [A.toCarrier_symm_apply] at h2'
      exact h2'
    exact congrArg AssocHilbert.Carrier.val (tendsto_nhds_unique h1 h2)
  let Φ : A.Carrier →L[ℂ] lp (fun _ : ι ↦ A.Carrier) 2 := ⟨Φ_lin, hΦ_cont⟩
  let K : ℝ := ‖Φ‖
  have hbessel_f (f : H) : Summable (fun i ↦ A.norm (E i f) ^ 2) ∧
      ∑' i, A.norm (E i f) ^ 2 ≤ K ^ 2 * A.norm f ^ 2 := by
    refine ⟨isSquareSummable_iff_forall.mp (hsq f) A, ?_⟩
    have hnorm : ‖Φ (A.toCarrier f)‖ ^ 2 = ∑' i, A.norm (E i f) ^ 2 := by
      have hp : 0 < (2 : ENNReal).toReal := by norm_num
      have hlp := lp.norm_rpow_eq_tsum hp (Φ (A.toCarrier f))
      have hrpow : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
      rw [hrpow, Real.rpow_two] at hlp
      exact hlp.trans (tsum_congr fun i ↦ by
        rw [Real.rpow_two, A.norm_def]; dsimp [Φ, Φ_lin]; rw [A.val_toCarrier])
    rw [← hnorm]
    have hle : ‖Φ (A.toCarrier f)‖ ≤ K * A.norm f := by
      rw [A.norm_def]; exact Φ.le_opNorm (A.toCarrier f)
    nlinarith [norm_nonneg (Φ (A.toCarrier f)), A.norm_nonneg f]
  let L : H →L[ℂ] KreinPow ι H :=
    KreinPow.liftCol E A (norm_nonneg Φ) (fun f ↦ (hbessel_f f).1) (fun f ↦ (hbessel_f f).2)
  have hbessel_adj (u : A.Carrier) :
      Summable (fun i ↦ ‖(A.conjCLM (E i)).adjoint u‖ ^ 2) ∧
      ∑' i, ‖(A.conjCLM (E i)).adjoint u‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 := by
    have hadj_eq (i : ι) :
        (A.conjCLM (E i)).adjoint u = A.symmetryCLM (A.toCarrier (E i (A.symmetry u.val))) := by
      have h1 : A.conjCLM (E i) =
          A.symmetryCLM.comp ((A.conjCLM (E i)).adjoint.comp A.symmetryCLM) := by
        rw [← A.conjCLM_kreinAdjoint, (hreg i).kreinAdjoint_proj]
      have h2 := congrArg (fun T : A.Carrier →L[ℂ] A.Carrier ↦
        A.symmetryCLM (T (A.symmetryCLM u))) h1
      have hsym (w : A.Carrier) : A.symmetryCLM (A.symmetryCLM w) = w :=
        DFunLike.congr_fun A.symmetryCLM_comp_self w
      dsimp only [ContinuousLinearMap.comp_apply] at h2
      rw [hsym, hsym] at h2
      simpa [AssocHilbert.conjCLM_apply] using h2.symm
    have hnorm_eq (i : ι) :
        ‖(A.conjCLM (E i)).adjoint u‖ ^ 2 = A.norm (E i (A.symmetry u.val)) ^ 2 := by
      rw [hadj_eq i, A.norm_symmetryCLM_apply, ← A.norm_def]
    simp only [hnorm_eq]
    have hsym := hbessel_f (A.symmetry u.val)
    rw [A.norm_symmetry, A.norm_def] at hsym
    have hu_eq : A.toCarrier u.val = u := by ext; exact A.val_toCarrier u.val
    rwa [hu_eq] at hsym
  obtain ⟨S, _, hS⟩ :=
    KreinPow.exists_clm_norm_le_hasSum_of_adjoint_bessel A E (norm_nonneg Φ) hbessel_adj
  refine ⟨S.comp L, fun x ↦ ?_⟩
  have h1 := hS (L x)
  have hfun : (fun i ↦ E i (L x i)) = fun i ↦ E i x := funext fun i ↦ by
    have hLi : L x i = E i x := KreinPow.liftCol_apply E A _ _ _ x i
    rw [hLi]; exact (hreg i).proj_idem x
  rwa [hfun] at h1

/-- **(B5) → (B6)**: Regularity of `(⨆ i, M i).topologicalClosure` together with
square-summability of `(hreg i).proj f` for all `f ∈ (⨆ i, M i).topologicalClosure` implies
global square-summability on `H`. -/
theorem forall_isSquareSummable_of_isRegular_topologicalClosure {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (hcl : IsRegular (⨆ i, M i).topologicalClosure)
    (hsq_cl : ∀ f ∈ (⨆ i, M i).topologicalClosure, IsSquareSummable (fun i ↦ (hreg i).proj f)) :
    ∀ f : H, IsSquareSummable (fun i ↦ (hreg i).proj f) := by
  intro f
  have hcomp (i : ι) : (hreg i).proj.comp hcl.proj = (hreg i).proj := by
    rw [← (hreg i).proj_isKreinProj.range_le_iff_comp_eq_left hcl.proj_isKreinProj,
      (hreg i).range_proj, hcl.range_proj]
    exact (le_iSup M i).trans (Submodule.le_topologicalClosure _)
  have hfun : (fun i ↦ (hreg i).proj f) = fun i ↦ (hreg i).proj (hcl.proj f) :=
    funext fun i ↦ (DFunLike.congr_fun (hcomp i) f).symm
  rw [hfun]; exact hsq_cl (hcl.proj f) (hcl.proj_apply_mem f)

/-- Fundamental six-way equivalence (Rovnyak 2021 / 2025) for unconditional orthogonal sums of
regular subspaces in a complex Kreĭn space. -/
theorem orthogonalSum_tfae {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    List.TFAE [
      ∃ A : AssocHilbert H, ∃ C > 0, ∀ s : Finset ι, A.opNorm (∑ i ∈ s, (hreg i).proj) ≤ C,
      ∀ A : AssocHilbert H, ∃ C > 0, ∀ s : Finset ι, A.opNorm (∑ i ∈ s, (hreg i).proj) ≤ C,
      ∃ P : H →L[ℂ] H, ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (P x),
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (F : ι → K →L[ℂ] K) (X : H ≃L[ℂ] K),
        (∀ i, IsStarProjection (F i)) ∧ Pairwise (fun i j ↦ (F i).comp (F j) = 0) ∧
          ∀ i, (hreg i).proj =
            X.symm.toContinuousLinearMap.comp ((F i).comp X.toContinuousLinearMap),
      ∀ f : H, IsSquareSummable (fun i ↦ (hreg i).proj f),
      IsRegular (⨆ i, M i).topologicalClosure ∧
        ∀ f ∈ (⨆ i, M i).topologicalClosure, IsSquareSummable (fun i ↦ (hreg i).proj f) ] := by
  tfae_have 1 → 3 := fun ⟨A, _, _, hC⟩ ↦ hasSum_proj_of_opNorm_sum_le hreg A hC
  tfae_have 3 → 4 := fun ⟨_, hsum⟩ ↦ hilbertSimilarity_of_hasSum_proj hreg horth hsum
  tfae_have 4 → 2 := fun ⟨_, _, _, _, F, X, hstar, hForth, hconj⟩ A ↦
    opNorm_sum_le_of_hilbertSimilarity hreg F X hstar hForth hconj A
  tfae_have 2 → 1 := fun h ↦ let ⟨A⟩ := nonempty_assocHilbert H; ⟨A, h A⟩
  tfae_have 1 → 5 := fun ⟨A, _, _, hC⟩ f ↦
    isSquareSummable_iff.mpr ⟨A, (A.summable_norm_sq_of_opNorm_sum_le _ hC f).1⟩
  tfae_have 5 → 3 := hasSum_proj_of_forall_isSquareSummable hreg
  tfae_have 3 → 6 := fun ⟨_, hsum⟩ ↦ by
    obtain ⟨hP, hrange, _⟩ := isKreinProj_and_range_ker_of_hasSum_proj hreg horth hsum
    obtain ⟨A⟩ := nonempty_assocHilbert H
    obtain ⟨C, _, hC⟩ := A.exists_opNorm_finset_sum_le_of_hasSum _ fun x ↦ ⟨_, hsum x⟩
    exact ⟨hrange ▸ hP.isRegular_range, fun f _ ↦
      isSquareSummable_iff.mpr ⟨A, (A.summable_norm_sq_of_opNorm_sum_le _ hC f).1⟩⟩
  tfae_have 6 → 5 := fun ⟨hcl, hsq⟩ ↦
    forall_isSquareSummable_of_isRegular_topologicalClosure hreg hcl hsq
  tfae_finish

/-- Equivalence between **(B2_exists)** and **(B3)**. -/
theorem exists_opNorm_sum_le_iff_exists_hasSum_proj {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    (∃ A : AssocHilbert H, ∃ C > 0, ∀ s : Finset ι, A.opNorm (∑ i ∈ s, (hreg i).proj) ≤ C) ↔
      ∃ P : H →L[ℂ] H, ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (P x) :=
  (orthogonalSum_tfae hreg horth).out 1 3 (by rfl) (by rfl)

/-- Equivalence between **(B3)** and Hilbert-space similarity **(B4)**. -/
theorem exists_hasSum_proj_iff_hilbertSimilarity {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    (∃ P : H →L[ℂ] H, ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (P x)) ↔
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (F : ι → K →L[ℂ] K) (X : H ≃L[ℂ] K),
        (∀ i, IsStarProjection (F i)) ∧ Pairwise (fun i j ↦ (F i).comp (F j) = 0) ∧
          ∀ i, (hreg i).proj =
            X.symm.toContinuousLinearMap.comp ((F i).comp X.toContinuousLinearMap) :=
  (orthogonalSum_tfae hreg horth).out 3 4 (by rfl) (by rfl)

/-- Equivalence between **(B3)** and regularity of `(⨆ i, M i).topologicalClosure` plus
square-summability **(B5)** (Rovnyak Corollary 1.5). -/
theorem exists_hasSum_proj_iff_isRegular_and_isSquareSummable {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j))) :
    (∃ P : H →L[ℂ] H, ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (P x)) ↔
      IsRegular (⨆ i, M i).topologicalClosure ∧
        ∀ f ∈ (⨆ i, M i).topologicalClosure, IsSquareSummable (fun i ↦ (hreg i).proj f) :=
  (orthogonalSum_tfae hreg horth).out 3 6 (by rfl) (by rfl)

private lemma coord_eq_proj_of_hasSum {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j)))
    {f : ι → H} (hf : ∀ i, f i ∈ M i) {g : H} (hfg : HasSum f g) (j : ι) :
    (hreg j).proj g = f j := by
  classical
  have h1 : HasSum (fun i ↦ (hreg j).proj (f i)) ((hreg j).proj g) :=
    hfg.map (hreg j).proj.toLinearMap.toAddMonoidHom (hreg j).proj.continuous
  have hsingle : HasSum (fun i ↦ (hreg j).proj (f i)) (f j) := by
    refine (hasSum_ite_eq j (f j)).congr_fun fun i ↦ ?_
    split_ifs with hij
    · subst hij; exact (hreg i).proj_eq_self_of_mem (hf i)
    · exact (hreg j).proj_eq_zero_of_mem_kreinOrthogonal
        (areKreinOrthogonal_iff_le_kreinOrthogonal.mp (horth hij).symm (hf i))
  exact h1.unique hsingle

/-- Under unconditional projection convergence **(B3)**, a family `f : ι → H` with `f i ∈ M i` is
unconditionally summable in `H` if and only if it is square-summable (`IsSquareSummable f`). -/
theorem hasSum_coord_iff_isSquareSummable_of_hasSum_proj {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j)))
    {P : H →L[ℂ] H} (hsum : ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (P x))
    {f : ι → H} (hf : ∀ i, f i ∈ M i) :
    (∃ g : H, HasSum f g) ↔ IsSquareSummable f := by
  have h24 : (∃ Q : H →L[ℂ] H, ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (Q x)) ↔
      ∀ x : H, IsSquareSummable (fun i ↦ (hreg i).proj x) :=
    (orthogonalSum_tfae hreg horth).out 3 5 (by rfl) (by rfl)
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hsq ↦ ?_⟩
  · have hfun : f = fun i ↦ (hreg i).proj g :=
      funext fun j ↦ (coord_eq_proj_of_hasSum hreg horth hf hg j).symm
    rw [hfun]; exact h24.mp ⟨P, hsum⟩ g
  · obtain ⟨A⟩ := nonempty_assocHilbert H
    obtain ⟨C, _, hC⟩ := A.exists_opNorm_finset_sum_le_of_hasSum _ fun x ↦ ⟨P x, hsum x⟩
    obtain ⟨S, _, hS⟩ := A.exists_clm_hasSum_of_opNorm_sum_le (fun i ↦ (hreg i).proj) hC
    let x : KreinPow ι H := ⟨f, hsq⟩
    refine ⟨S x, (hS x).congr_fun fun i ↦ ?_⟩
    exact ((hreg i).proj_eq_self_of_mem (hf i)).symm

/-- Under **(B3)**, every element `g ∈ (⨆ i, M i).topologicalClosure` decomposes uniquely as an
unconditional sum `HasSum f g` with `f i ∈ M i` (namely `f i = (hreg i).proj g`). -/
theorem existsUnique_hasSum_mem_topologicalClosure_of_hasSum_proj {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j)))
    {P : H →L[ℂ] H} (hsum : ∀ x : H, HasSum (fun i ↦ (hreg i).proj x) (P x))
    {g : H} (hg : g ∈ (⨆ i, M i).topologicalClosure) :
    ∃! f : ι → H, (∀ i, f i ∈ M i) ∧ HasSum f g := by
  obtain ⟨hP, hrange, _⟩ := isKreinProj_and_range_ker_of_hasSum_proj hreg horth hsum
  have hPg : P g = g := by
    rw [← hrange] at hg; obtain ⟨y, rfl⟩ := hg
    exact ContinuousLinearMap.IsIdempotentElem.apply_idem hP.isIdempotentElem y
  have hsum_g := hsum g; rw [hPg] at hsum_g
  refine ⟨fun i ↦ (hreg i).proj g, ⟨fun i ↦ (hreg i).proj_apply_mem g, hsum_g⟩, ?_⟩
  rintro f ⟨hfM, hfg⟩; ext j; exact (coord_eq_proj_of_hasSum hreg horth hfM hfg j).symm

/-- Indefinite Parseval identity: if `HasSum f x` and `HasSum g y` with `f i, g i ∈ M i` for
pairwise Kreĭn-orthogonal regular subspaces `(M i)`, then `HasSum (fun i ↦ kreinInner (f i) (g i))
(kreinInner x y)`. -/
theorem hasSum_kreinInner_of_hasSum_proj {M : ι → Submodule ℂ H}
    (hreg : ∀ i, IsRegular (M i))
    (horth : Pairwise (fun i j ↦ AreKreinOrthogonal (M i) (M j)))
    {P : H →L[ℂ] H} (hsum : ∀ z : H, HasSum (fun i ↦ (hreg i).proj z) (P z))
    {f g : ι → H} (hf : ∀ i, f i ∈ M i) (hg : ∀ i, g i ∈ M i)
    {x y : H} (hfx : HasSum f x) (hgy : HasSum g y) :
    HasSum (fun i ↦ kreinInner (f i) (g i)) (kreinInner x y) := by
  classical
  have hsqf : IsSquareSummable f :=
    (hasSum_coord_iff_isSquareSummable_of_hasSum_proj hreg horth hsum hf).mp ⟨x, hfx⟩
  have hsqg : IsSquareSummable g :=
    (hasSum_coord_iff_isSquareSummable_of_hasSum_proj hreg horth hsum hg).mp ⟨y, hgy⟩
  have hsumm : Summable (fun i ↦ kreinInner (f i) (g i)) :=
    kreinPow_summable_kreinInner ⟨f, hsqf⟩ ⟨g, hsqg⟩
  suffices h : ∑' i, kreinInner (f i) (g i) = kreinInner x y from h ▸ hsumm.hasSum
  let l1 : H →+ ℂ :=
    { toFun := fun u ↦ kreinInner u y, map_zero' := kreinInner_zero_left y
      map_add' := fun u v ↦ kreinInner_add_left u v y }
  have hl : HasSum (fun i ↦ kreinInner (f i) y) (kreinInner x y) :=
    hfx.map l1 (continuous_kreinInner.comp (continuous_id.prodMk continuous_const))
  rw [← hl.tsum_eq]; refine tsum_congr fun i ↦ ?_
  let r1 : H →+ ℂ :=
    { toFun := fun v ↦ kreinInner (f i) v, map_zero' := kreinInner_zero_right (f i)
      map_add' := fun u v ↦ kreinInner_add_right (f i) u v }
  have hr : HasSum (fun j ↦ kreinInner (f i) (g j)) (kreinInner (f i) y) :=
    hgy.map r1 (continuous_kreinInner.comp (continuous_const.prodMk continuous_id))
  rw [← hr.tsum_eq, tsum_eq_single i]
  intro j hji; exact areKreinOrthogonal_iff.mp (horth hji.symm) _ (hf i) _ (hg j)

end InfiniteOrthogonalSums

/-! ### 3. Concrete Infinite-Dimensional Witness -/

section Witnesses

private theorem witness_kreinPow_infinite_regular_orthogonal_sum :
    let _ := ofProd ℂ ℂ
    let H₂ := WithLp 2 (ℂ × ℂ)
    let K := KreinPow ℕ H₂
    let P : ℕ → K →L[ℂ] K := fun n ↦ (KreinPow.single n).comp (KreinPow.eval n)
    let M : ℕ → Submodule ℂ K := fun n ↦ LinearMap.range (P n).toLinearMap
    ∃ hreg : ∀ n, IsRegular (M n),
      Pairwise (fun m n ↦ AreKreinOrthogonal (M m) (M n)) ∧
      (∀ n, ¬ IsUniformlyPositive (M n) ∧ ¬ IsUniformlyNegative (M n)) ∧
      (∀ x : K, HasSum (fun n ↦ (hreg n).proj x) x) := by
  classical
  let _ := ofProd ℂ ℂ
  let H₂ := WithLp 2 (ℂ × ℂ)
  let K := KreinPow ℕ H₂
  let P : ℕ → K →L[ℂ] K := fun n ↦ (KreinPow.single n).comp (KreinPow.eval n)
  let M : ℕ → Submodule ℂ K := fun n ↦ LinearMap.range (P n).toLinearMap
  have hPapply (n : ℕ) (x : K) : P n x = KreinPow.single n (x n) := by
    change KreinPow.single n (KreinPow.eval n x) = KreinPow.single n (x n)
    rw [KreinPow.eval_apply]
  have hP_idem (n : ℕ) : IsIdempotentElem (P n) := by
    rw [isIdempotentElem_iff]; refine ContinuousLinearMap.ext fun x ↦ ?_
    change P n (P n x) = P n x; rw [hPapply, hPapply, KreinPow.single_apply_self]
  have hP_sa (n : ℕ) : ContinuousLinearMap.IsKreinSelfAdjoint (P n) := by
    rw [ContinuousLinearMap.isKreinSelfAdjoint_iff_kreinInner]; intro x y
    rw [hPapply, hPapply, KreinPow.kreinInner_single_left, KreinPow.kreinInner_single_right]
  have hP_proj (n : ℕ) : ContinuousLinearMap.IsKreinProj (P n) :=
    ContinuousLinearMap.isKreinProj_iff.mpr ⟨hP_idem n, hP_sa n⟩
  have hreg : ∀ n, IsRegular (M n) := fun n ↦ (hP_proj n).isRegular_range
  have hproj_eq (n : ℕ) : (hreg n).proj = P n := by
    symm; rw [IsRegular.eq_proj_iff]; exact ⟨hP_proj n, rfl⟩
  have horth : Pairwise (fun m n ↦ AreKreinOrthogonal (M m) (M n)) := by
    intro m n hmn; rw [ContinuousLinearMap.areKreinOrthogonal_range_iff]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change ContinuousLinearMap.kreinAdjoint (P m) (P n x) = 0
    rw [(hP_sa m).kreinAdjoint_eq, hPapply, hPapply, KreinPow.single_apply_of_ne hmn (x n),
      map_zero]
  refine ⟨hreg, horth, fun n ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · intro hup
    obtain ⟨A, δ, hδ, hcoer⟩ := isUniformlyPositive_iff.mp hup
    let v : K := KreinPow.single n (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)))
    have hvM : v ∈ M n := ⟨v, by
      change P n v = v; rw [hPapply]; dsimp only [v]; rw [KreinPow.single_apply_self]⟩
    have h1 := hcoer v hvM
    have hkv : (kreinInner v v).re = -1 := by
      dsimp only [v]
      rw [KreinPow.kreinInner_single_left, KreinPow.single_apply_self, ofProd_kreinInner]; simp
    nlinarith [sq_nonneg (A.norm v)]
  · intro hun
    obtain ⟨A, δ, hδ, hcoer⟩ := isUniformlyNegative_iff.mp hun
    let v : K := KreinPow.single n (WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)))
    have hvM : v ∈ M n := ⟨v, by
      change P n v = v; rw [hPapply]; dsimp only [v]; rw [KreinPow.single_apply_self]⟩
    have h1 := hcoer v hvM
    have hkv : (kreinInner v v).re = 1 := by
      dsimp only [v]
      rw [KreinPow.kreinInner_single_left, KreinPow.single_apply_self, ofProd_kreinInner]; simp
    nlinarith [sq_nonneg (A.norm v)]
  · have hfun : (fun n ↦ (hreg n).proj x) = fun n ↦ KreinPow.single n (x n) :=
      funext fun n ↦ by rw [hproj_eq n, hPapply]
    rw [hfun]; exact KreinPow.hasSum_single x

end Witnesses

end KreinSpace

end PaperLib
