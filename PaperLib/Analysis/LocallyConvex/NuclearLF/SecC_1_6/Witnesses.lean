/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.DualIsomorphism
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.StrictInductive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Concrete Non-Vacuity and Sharpness Witnesses for Countable Inductive-Limit Duality

This module exhibits two non-degenerate infinite-dimensional inductive limits of complex locally
convex spaces, establishing both intended-domain non-vacuity and sharpness of the regularity
hypotheses:

1. **Strict LF-space of finitely supported complex sequences
   (`LocallyConvex.finiteSeqStep`, `LocallyConvex.CountableInductiveLimit finiteSeqStep`)**:
   the canonical inductive limit $\mathbb{C}^{(\mathbb{N})} = \varinjlim_n \mathbb{C}^n$ with
   stages `EuclideanSpace ℂ (Fin n)` and zero-padding isometric step inclusions. Every stage is
   complete and Hausdorff, every step is a closed embedding, the limit is genuinely
   infinite-dimensional (no stage covers it), Hausdorff, regular, and satisfies both the weak-dual
   and strong-dual topological isomorphisms.
2. **Dense non-closed strict inductive system inside $\ell^2(\mathbb{N}, \mathbb{C})$
   (`LocallyConvex.dyadicStage`, `LocallyConvex.dyadicUnion`, `LocallyConvex.dyadicStep`,
   `LocallyConvex.dyadicIncl`)**:
   taking $D \subset \ell^2$ to be the dense subspace of finitely supported sequences and
   $v_r \in \ell^2$ ($r \in \mathbb{N}$) to be sequences supported on pairwise disjoint infinite
   dyadic blocks $\{2^r (2k + 1) : k \in \mathbb{N}\}$ with amplitude $2^{-k}$, the ascending
   subspaces $E_m = \mathrm{span}_{\mathbb{C}}(D \cup \{v_0, \dots, v_{m-1}\})$ and their union
   $L = \bigcup_m E_m$ (all equipped with the $\ell^2$ subspace norm) satisfy:
   - Every step $E_m \hookrightarrow E_{m+1}$ is a strict (isometric) embedding whose range is
     **not closed** (since $D$ is dense in every $E_m$ while $v_m \in E_{m+1} \setminus E_m$).
   - The $\ell^2$-subspace topology on $L$ coincides with the locally convex final topology
     `TauCeti.finalLocallyConvexTopology` of the inclusions $\iota_m \colon E_m \hookrightarrow L$
     (proved directly from density of $D \subseteq E_0$ in $L$).
   - **Sharpness of Schaefer Ch. II, 6.5 and Lemma C.1.6.1(2)**: the unit ball $B$ of $L$ is von
     Neumann bounded, yet is **not** contained in any stage $\iota_m(E_m)$ (so regularity fails).
   - **Sharpness of Remark C.1.6.2 (Bosch–Kučera–McKennon)**: every bounded subset $B \subseteq L$
     **is** contained in $\overline{\iota_0(B_0)}^L$ for a bounded subset $B_0 \subseteq E_0$ (the
     $D$-ball), so closure-regularity holds and the strong-dual precomposition map
     $L'_\beta \to \varprojlim (E_m)'_\beta$ is still a linear topological isomorphism.

## Main declarations

- `LocallyConvex.finiteSeqStep`, `LocallyConvex.isometry_finiteSeqStep`,
  `LocallyConvex.isClosedEmbedding_finiteSeqStep`,
  `LocallyConvex.exists_not_mem_range_of_finiteSeqStep`,
  `LocallyConvex.t2Space_countableInductiveLimit_finiteSeqStep`,
  `LocallyConvex.finiteSeqWeakDualEquiv`, `LocallyConvex.finiteSeqStrongDualEquiv`
- `LocallyConvex.dyadicVec`, `LocallyConvex.dyadicStage`, `LocallyConvex.dyadicUnion`,
  `LocallyConvex.dyadicStep`, `LocallyConvex.dyadicIncl`,
  `LocallyConvex.isEmbedding_dyadicStep`, `LocallyConvex.not_isClosedEmbedding_dyadicStep`,
  `LocallyConvex.dyadicUnion_topology_eq_final`,
  `LocallyConvex.dyadicUnion_not_regular`, `LocallyConvex.dyadicUnion_closureRegular`,
  `LocallyConvex.dyadicUnion_isHomeomorph_strongDualPrecomp`
-/

@[expose] public section

noncomputable section

open Bornology ContinuousLinearMap Filter Function Metric Set TopologicalSpace Topology
open scoped ComplexOrder NNReal

namespace LocallyConvex

/-! ### Witness 1: Strict LF-space `ℂ^(ℕ) = lim_n EuclideanSpace ℂ (Fin n)` -/

section FiniteSeqWitness

/-- Zero-padding step inclusion `EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))`. -/
def finiteSeqStep (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun i : Fin (n + 1) ↦
        if h : i.1 < n then x.ofLp ⟨i.1, h⟩ else 0
      map_add' x y := by
        ext i
        by_cases h : i.1 < n <;> simp [h]
      map_smul' c x := by
        ext i
        by_cases h : i.1 < n <;> simp [h] }

/-- Evaluation of `finiteSeqStep` on coordinates. -/
@[simp, grind =]
theorem finiteSeqStep_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) (i : Fin (n + 1)) :
    (finiteSeqStep n x).ofLp i = if h : i.1 < n then x.ofLp ⟨i.1, h⟩ else 0 := rfl

/-- `finiteSeqStep n` is an isometry. -/
theorem isometry_finiteSeqStep (n : ℕ) : Isometry (finiteSeqStep n) := by
  refine AddMonoidHomClass.isometry_of_norm (finiteSeqStep n) fun x ↦ ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hlast : (finiteSeqStep n x).ofLp (Fin.last n) = 0 := by simp [finiteSeqStep_apply]
  have hcast : ∀ i : Fin n, (finiteSeqStep n x).ofLp i.castSucc = x.ofLp i := fun i ↦ by
    simp [finiteSeqStep_apply, i.isLt]
  simp [hlast, hcast]

/-- Every step `finiteSeqStep n` is a closed topological embedding. -/
theorem isClosedEmbedding_finiteSeqStep (n : ℕ) : IsClosedEmbedding (finiteSeqStep n) :=
  isClosedEmbedding_of_isEmbedding_of_completeSpace (finiteSeqStep n)
    (isometry_finiteSeqStep n).isEmbedding

/-- `CountableInductiveLimit finiteSeqStep` is genuinely infinite-dimensional: no single stage
`EuclideanSpace ℂ (Fin n)` covers it. -/
theorem exists_not_mem_range_of_finiteSeqStep (n : ℕ) :
    ∃ z : CountableInductiveLimit finiteSeqStep,
      z ∉ range (CountableInductiveLimit.of finiteSeqStep n) := by
  let eLast : EuclideanSpace ℂ (Fin (n + 1)) :=
    WithLp.toLp 2 fun i : Fin (n + 1) ↦ if i = Fin.last n then 1 else 0
  refine ⟨CountableInductiveLimit.of finiteSeqStep (n + 1) eLast, ?_⟩
  rintro ⟨x, hx⟩
  have hstep : CountableInductiveLimit.of finiteSeqStep (n + 1) (finiteSeqStep n x) =
      CountableInductiveLimit.of finiteSeqStep (n + 1) eLast := by
    rwa [CountableInductiveLimit.of_apply_T]
  have heq : finiteSeqStep n x = eLast :=
    CountableInductiveLimit.of_injective (fun k ↦ (isometry_finiteSeqStep k).injective) (n + 1)
      hstep
  have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ v.ofLp (Fin.last n)) heq
  simp [eLast, finiteSeqStep_apply] at hcoord

/-- The strict LF-space `CountableInductiveLimit finiteSeqStep` is Hausdorff (`T2Space`). -/
theorem t2Space_countableInductiveLimit_finiteSeqStep :
    T2Space (CountableInductiveLimit finiteSeqStep) :=
  CountableInductiveLimit.t2Space_of_isEmbedding fun n ↦ (isometry_finiteSeqStep n).isEmbedding

/-- Weak-dual topological isomorphism for `CountableInductiveLimit finiteSeqStep`. -/
def finiteSeqWeakDualEquiv :
    WeakDual ℂ (CountableInductiveLimit finiteSeqStep) ≃L[ℂ]
      weakDualProjectiveLimit finiteSeqStep :=
  weakDualEquiv (CountableInductiveLimit.of_comp_T finiteSeqStep)
    (CountableInductiveLimit.of_injective fun n ↦ (isometry_finiteSeqStep n).injective)
    (CountableInductiveLimit.exists_of finiteSeqStep)
    fun ψ hψ ↦ (CountableInductiveLimit.continuous_iff_continuous_comp finiteSeqStep ψ).2 hψ

/-- Strong-dual topological isomorphism for `CountableInductiveLimit finiteSeqStep`. -/
def finiteSeqStrongDualEquiv :
    StrongDual ℂ (CountableInductiveLimit finiteSeqStep) ≃L[ℂ]
      strongDualProjectiveLimit finiteSeqStep :=
  strongDualEquivOfRegular (CountableInductiveLimit.of_comp_T finiteSeqStep)
    (CountableInductiveLimit.of_injective fun n ↦ (isometry_finiteSeqStep n).injective)
    (CountableInductiveLimit.exists_of finiteSeqStep)
    (fun ψ hψ ↦ (CountableInductiveLimit.continuous_iff_continuous_comp finiteSeqStep ψ).2 hψ)
    fun B hB ↦ by
      obtain ⟨m, B_m, hBm, rfl⟩ :=
        CountableInductiveLimit.exists_stage_isVonNBounded_of_isClosedEmbedding
          isClosedEmbedding_finiteSeqStep hB
      exact ⟨m, B_m, hBm, Subset.rfl⟩

end FiniteSeqWitness

/-! ### Witness 2: Dense non-closed strict inductive system inside `ℓ²(ℕ, ℂ)` -/

section DyadicLp2Witness

/-- The ambient Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev ell2Nat : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The dense subspace of finitely supported sequences inside `ℓ²(ℕ, ℂ)`. -/
def finSuppEll2 : Submodule ℂ ell2Nat where
  carrier := {x : ell2Nat | {n : ℕ | x.1 n ≠ 0}.Finite}
  add_mem' {x y} hx hy := (hx.union hy).subset fun n hn ↦ by
    by_contra h
    rw [mem_union, not_or] at h
    have h0 : x.1 n + y.1 n = 0 := by
      have hx0 : x.1 n = 0 := not_not.mp h.1
      have hy0 : y.1 n = 0 := not_not.mp h.2
      simp [hx0, hy0]
    exact hn h0
  zero_mem' := by simp
  smul_mem' c x hx := hx.subset fun n hn ↦ by
    intro hx0
    apply hn
    change c * x.1 n = 0
    simp [hx0]

private lemma mem_finSuppEll2_iff (x : ell2Nat) :
    x ∈ finSuppEll2 ↔ {n : ℕ | x.1 n ≠ 0}.Finite := Iff.rfl

/-- Dyadic-block index map `(r, k) ↦ 2^r * (2 * k + 1)`. -/
def dyadicIdx (r k : ℕ) : ℕ := 2 ^ r * (2 * k + 1)

private lemma dyadicIdx_injective_pair :
    ∀ {r₁ k₁ r₂ k₂ : ℕ}, dyadicIdx r₁ k₁ = dyadicIdx r₂ k₂ → r₁ = r₂ ∧ k₁ = k₂ := by
  intro r₁ k₁ r₂ k₂ h
  simp only [dyadicIdx] at h
  have hodd₁ : Odd (2 * k₁ + 1) := ⟨k₁, by ring⟩
  have hodd₂ : Odd (2 * k₂ + 1) := ⟨k₂, by ring⟩
  have hr : r₁ = r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : 2 ^ (r₁ + 1) ∣ 2 ^ r₂ := Nat.pow_dvd_pow 2 hlt
      have hdvd_lhs : 2 ^ (r₁ + 1) ∣ 2 ^ r₁ * (2 * k₁ + 1) := by
        rw [h]
        exact dvd_mul_of_dvd_left hdvd _
      rw [pow_succ] at hdvd_lhs
      have h2dvd : 2 ∣ 2 * k₁ + 1 := (mul_dvd_mul_iff_left (by positivity : 2 ^ r₁ ≠ 0)).mp hdvd_lhs
      exact (Nat.not_even_iff_odd.mpr hodd₁) (even_iff_two_dvd.mpr h2dvd)
    · have hdvd : 2 ^ (r₂ + 1) ∣ 2 ^ r₁ := Nat.pow_dvd_pow 2 hgt
      have hdvd_rhs : 2 ^ (r₂ + 1) ∣ 2 ^ r₂ * (2 * k₂ + 1) := by
        rw [← h]
        exact dvd_mul_of_dvd_left hdvd _
      rw [pow_succ] at hdvd_rhs
      have h2dvd : 2 ∣ 2 * k₂ + 1 := (mul_dvd_mul_iff_left (by positivity : 2 ^ r₂ ≠ 0)).mp hdvd_rhs
      exact (Nat.not_even_iff_odd.mpr hodd₂) (even_iff_two_dvd.mpr h2dvd)
  subst hr
  have hk_eq : 2 * k₁ + 1 = 2 * k₂ + 1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ r₁) h
  exact ⟨rfl, by omega⟩

/-- The raw sequence `dyadicSeq r : ℕ → ℂ` taking value `(2 : ℂ)⁻¹ ^ k` at `2^r * (2 * k + 1)`
and `0` elsewhere. -/
def dyadicSeq (r : ℕ) (n : ℕ) : ℂ :=
  @dite _ (∃ k : ℕ, n = dyadicIdx r k) (Classical.propDecidable _)
    (fun h ↦ ((2 : ℝ)⁻¹ ^ h.choose : ℂ)) (fun _ ↦ 0)

private lemma dyadicSeq_apply_idx (r k : ℕ) :
    dyadicSeq r (dyadicIdx r k) = ((2 : ℝ)⁻¹ ^ k : ℂ) := by
  have hex : ∃ k' : ℕ, dyadicIdx r k = dyadicIdx r k' := ⟨k, rfl⟩
  rw [dyadicSeq, dite_eq_left hex]
  have hk : hex.choose = k := (dyadicIdx_injective_pair hex.choose_spec.symm).2
  rw [hk]

private lemma dyadicSeq_apply_ne_idx (r₁ r₂ k : ℕ) (hne : r₁ ≠ r₂) :
    dyadicSeq r₁ (dyadicIdx r₂ k) = 0 := by
  rw [dyadicSeq, dite_eq_right]
  rintro ⟨k₁, hk₁⟩
  exact hne (dyadicIdx_injective_pair hk₁.symm).1

private lemma dyadicSeq_apply_not_mem_range (r n : ℕ) (hn : n ∉ range (dyadicIdx r)) :
    dyadicSeq r n = 0 := by
  rw [dyadicSeq, dite_eq_right]
  rintro ⟨k, rfl⟩
  exact hn ⟨k, rfl⟩

/-- `dyadicSeq r` belongs to `ℓ²(ℕ, ℂ)`. -/
theorem memℓp_dyadicSeq (r : ℕ) : Memℓp (dyadicSeq r) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hgeom : Summable fun k : ℕ ↦ ((1 / 4 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hcomp : Summable (fun k : ℕ ↦ ‖dyadicSeq r (dyadicIdx r k)‖ ^ (2 : ENNReal).toReal) := by
    refine hgeom.congr fun k ↦ ?_
    rw [dyadicSeq_apply_idx, ENNReal.toReal_ofNat]
    have hnorm : ‖((2 : ℝ)⁻¹ ^ k : ℂ)‖ = (2 : ℝ)⁻¹ ^ k := by
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm, Real.rpow_two, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hmap : Function.Injective (dyadicIdx r) :=
    fun k₁ k₂ h ↦ (dyadicIdx_injective_pair h).2
  have hsupp : ∀ n ∉ range (dyadicIdx r), ‖dyadicSeq r n‖ ^ (2 : ENNReal).toReal = 0 := by
    intro n hn
    rw [dyadicSeq_apply_not_mem_range r n hn, norm_zero, ENNReal.toReal_ofNat,
      Real.zero_rpow (by norm_num)]
  exact (hmap.summable_iff hsupp).mp hcomp

/-- The `r`-th dyadic-block vector in `ℓ²(ℕ, ℂ)`, supported on `{2^r * (2 * k + 1) | k : ℕ}`
with nonzero amplitude `2⁻ᵏ`. -/
def dyadicVec (r : ℕ) : ell2Nat := ⟨dyadicSeq r, memℓp_dyadicSeq r⟩

/-- Coordinate evaluation of `dyadicVec r` on its own dyadic block. -/
theorem dyadicVec_apply_idx (r k : ℕ) :
    (dyadicVec r).1 (2 ^ r * (2 * k + 1)) = ((2 : ℝ)⁻¹ ^ k : ℂ) :=
  dyadicSeq_apply_idx r k

/-- `dyadicVec r₁` vanishes on every dyadic block `r₂ ≠ r₁`. -/
theorem dyadicVec_apply_ne_idx {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) (k : ℕ) :
    (dyadicVec r₁).1 (2 ^ r₂ * (2 * k + 1)) = 0 :=
  dyadicSeq_apply_ne_idx r₁ r₂ k hne

/-- The `m`-th stage subspace `E_m = span_ℂ (finSuppEll2 ∪ {dyadicVec r | r < m})` inside
`ℓ²(ℕ, ℂ)`. -/
def dyadicStage (m : ℕ) : Submodule ℂ ell2Nat :=
  finSuppEll2 ⊔ Submodule.span ℂ (dyadicVec '' {r : ℕ | r < m})

/-- The union subspace `L = ⋃ m, E_m` inside `ℓ²(ℕ, ℂ)`. -/
def dyadicUnion : Submodule ℂ ell2Nat := ⨆ m : ℕ, dyadicStage m

/-- Monotonicity of `dyadicStage` in the stage index `m`. -/
theorem dyadicStage_mono {m n : ℕ} (hmn : m ≤ n) : dyadicStage m ≤ dyadicStage n :=
  sup_le_sup_left (Submodule.span_mono <| image_mono fun _ hr ↦ lt_of_lt_of_le hr hmn) _

/-- `dyadicVec m` does not lie in `dyadicStage m` because every element of `dyadicStage m`
vanishes for all sufficiently large `k` along the `m`-th dyadic block. -/
theorem dyadicVec_not_mem_dyadicStage (m : ℕ) : dyadicVec m ∉ dyadicStage m := by
  intro hmem
  rw [dyadicStage, Submodule.mem_sup] at hmem
  obtain ⟨u, hu, v, hv, huv⟩ := hmem
  have hv_zero : ∀ k : ℕ, v.1 (dyadicIdx m k) = 0 := by
    refine Submodule.span_induction (p := fun w _ ↦ ∀ k, w.1 (dyadicIdx m k) = 0)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, hr, rfl⟩ k
      exact dyadicSeq_apply_ne_idx r m k (ne_of_lt hr)
    · intro k; rfl
    · intro w₁ w₂ _ _ h₁ h₂ k
      change w₁.1 (dyadicIdx m k) + w₂.1 (dyadicIdx m k) = 0
      rw [h₁ k, h₂ k, add_zero]
    · intro c w _ hw k
      change c * w.1 (dyadicIdx m k) = 0
      rw [hw k, mul_zero]
  have hmap : Function.Injective (dyadicIdx m) :=
    fun k₁ k₂ h ↦ (dyadicIdx_injective_pair h).2
  have hfin : {k : ℕ | u.1 (dyadicIdx m k) ≠ 0}.Finite :=
    hu.preimage hmap.injOn
  obtain ⟨k, hk⟩ := hfin.exists_notMem
  have hu0 : u.1 (dyadicIdx m k) = 0 := not_not.mp hk
  have heq : (u + v).1 (dyadicIdx m k) = (dyadicVec m).1 (dyadicIdx m k) := by rw [huv]
  change u.1 (dyadicIdx m k) + v.1 (dyadicIdx m k) = dyadicSeq m (dyadicIdx m k) at heq
  rw [hu0, hv_zero k, add_zero, dyadicSeq_apply_idx] at heq
  have hne : ((2 : ℝ)⁻¹ ^ k : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_pow]
    exact_mod_cast (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k).ne'
  exact hne heq.symm

/-- `dyadicVec m` belongs to `dyadicStage (m + 1)`. -/
theorem dyadicVec_mem_dyadicStage_succ (m : ℕ) : dyadicVec m ∈ dyadicStage (m + 1) :=
  Submodule.mem_sup_right <| Submodule.subset_span ⟨m, Nat.lt_succ_self m, rfl⟩

/-- `dyadicVec m` belongs to `dyadicUnion`. -/
theorem dyadicVec_mem_dyadicUnion (m : ℕ) : dyadicVec m ∈ dyadicUnion :=
  Submodule.mem_iSup_of_mem (m + 1) (dyadicVec_mem_dyadicStage_succ m)

/-- The canonical isometric step inclusion `dyadicStage m →L[ℂ] dyadicStage (m + 1)`. -/
def dyadicStep (m : ℕ) : dyadicStage m →L[ℂ] dyadicStage (m + 1) where
  toLinearMap := Submodule.inclusion (dyadicStage_mono (Nat.le_succ m))
  cont := continuous_induced_rng.mpr continuous_subtype_val

/-- The canonical isometric stage inclusion `dyadicStage m →L[ℂ] dyadicUnion`. -/
def dyadicIncl (m : ℕ) : dyadicStage m →L[ℂ] dyadicUnion where
  toLinearMap := Submodule.inclusion (le_iSup dyadicStage m)
  cont := continuous_induced_rng.mpr continuous_subtype_val

/-- Step compatibility `dyadicIncl (m + 1) ∘ dyadicStep m = dyadicIncl m`. -/
@[simp]
theorem dyadicIncl_comp_step (m : ℕ) : (dyadicIncl (m + 1)).comp (dyadicStep m) = dyadicIncl m := by
  ext x
  rfl

/-- Every `dyadicStep m` is an isometry, hence a topological embedding. -/
theorem isometry_dyadicStep (m : ℕ) : Isometry (dyadicStep m) :=
  fun _ _ ↦ rfl

/-- Every `dyadicStep m` is a topological embedding. -/
theorem isEmbedding_dyadicStep (m : ℕ) : IsEmbedding (dyadicStep m) :=
  (isometry_dyadicStep m).isEmbedding

/-- Every `dyadicIncl m` is an isometry, hence a topological embedding. -/
theorem isometry_dyadicIncl (m : ℕ) : Isometry (dyadicIncl m) :=
  fun _ _ ↦ rfl

/-- Every `dyadicIncl m` is injective. -/
theorem dyadicIncl_injective (m : ℕ) : Injective (dyadicIncl m) :=
  (isometry_dyadicIncl m).injective

/-- The ranges of `dyadicIncl m` cover `dyadicUnion`. -/
theorem dyadicIncl_cover (x : dyadicUnion) : ∃ m, ∃ y : dyadicStage m, dyadicIncl m y = x := by
  have hx : x.1 ∈ ⨆ m : ℕ, dyadicStage m := x.2
  rw [Submodule.mem_iSup_of_directed dyadicStage (fun a b ↦
    ⟨max a b, dyadicStage_mono (le_max_left a b), dyadicStage_mono (le_max_right a b)⟩)] at hx
  obtain ⟨m, hm⟩ := hx
  exact ⟨m, ⟨x.1, hm⟩, rfl⟩

/-- Truncation of an element of `ℓ²(ℕ, ℂ)` to coordinates `< N` lies in `finSuppEll2` and converges
to `x` in `ℓ²`-norm. -/
private lemma exists_finSupp_approx (x : ell2Nat) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ell2Nat, u ∈ finSuppEll2 ∧ ‖u - x‖ < ε ∧ ‖u‖ ≤ ‖x‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hsum : Summable fun n : ℕ ↦ ‖x.1 n‖ ^ (2 : ℝ) := by
    have h := (memℓp_gen_iff hp).mp x.2
    simpa [ENNReal.toReal_ofNat] using h
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖x.1 n‖ ^ (2 : ℝ))
      atTop (𝓝 (∑' n : ℕ, ‖x.1 n‖ ^ (2 : ℝ))) :=
    hsum.hasSum.tendsto_sum_nat
  have hlt_ev : ∀ᶠ N in atTop,
      ∑' n : ℕ, ‖x.1 n‖ ^ (2 : ℝ) - ∑ n ∈ Finset.range N, ‖x.1 n‖ ^ (2 : ℝ) < ε ^ 2 := by
    have hsub_tend : Tendsto
        (fun N : ℕ ↦ ∑' n : ℕ, ‖x.1 n‖ ^ (2 : ℝ) - ∑ n ∈ Finset.range N, ‖x.1 n‖ ^ (2 : ℝ))
        atTop (𝓝 0) := by
      have h0 : (∑' n : ℕ, ‖x.1 n‖ ^ (2 : ℝ)) - (∑' n : ℕ, ‖x.1 n‖ ^ (2 : ℝ)) = 0 := sub_self _
      rw [← h0]
      exact tendsto_const_nhds.sub htend
    exact (tendsto_order.mp hsub_tend).2 (ε ^ 2) (sq_pos_of_pos hε)
  obtain ⟨N, hN⟩ := hlt_ev.exists
  let truncSeq : ℕ → ℂ := fun n ↦ if n < N then x.1 n else 0
  have htrunc_sum : Summable fun n : ℕ ↦ ‖truncSeq n‖ ^ (2 : ℝ) := by
    refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    by_cases h : n < N <;> simp [truncSeq, h]
  have htrunc_mem : Memℓp truncSeq 2 := by
    rw [memℓp_gen_iff hp]
    simpa [ENNReal.toReal_ofNat] using htrunc_sum
  let u : ell2Nat := ⟨truncSeq, htrunc_mem⟩
  have hu_fin : u ∈ finSuppEll2 := by
    rw [mem_finSuppEll2_iff]
    exact (finite_lt_nat N).subset fun n hn ↦ by
      change n < N
      by_contra h
      exact hn (by change truncSeq n = 0; simp [truncSeq, h])
  have hnorm_u : ‖u‖ ≤ ‖x‖ := by
    rw [lp.norm_eq_tsum_rpow hp u, lp.norm_eq_tsum_rpow hp x, ENNReal.toReal_ofNat]
    refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by norm_num)
    refine htrunc_sum.tsum_le_tsum (fun n ↦ ?_) hsum
    by_cases h : n < N <;> simp [u, truncSeq, h]
  have hnorm_diff : ‖u - x‖ < ε := by
    rw [lp.norm_eq_tsum_rpow hp (u - x)]
    have htsum_eq :
        ∑' n : ℕ, ‖(u - x).1 n‖ ^ (2 : ENNReal).toReal =
          ∑' n : ℕ, ‖x.1 n‖ ^ (2 : ℝ) - ∑ n ∈ Finset.range N, ‖x.1 n‖ ^ (2 : ℝ) := by
      have hadd := hsum.sum_add_tsum_compl (s := Finset.range N)
      have hterm : ∀ n : ℕ, ‖(u - x).1 n‖ ^ (2 : ℝ) =
          if n ∈ Finset.range N then 0 else ‖x.1 n‖ ^ (2 : ℝ) := fun n ↦ by
        have hval : (u - x).1 n = truncSeq n - x.1 n := rfl
        rw [hval]
        by_cases h : n < N
        · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr h
          rw [ite_eq_left hmem]
          simp [truncSeq, h]
        · have hnot : n ∉ Finset.range N := by simpa [Finset.mem_range] using h
          rw [ite_eq_right hnot]
          simp [truncSeq, h]
      have hcompl :
          ∑' n : ℕ, ‖(u - x).1 n‖ ^ (2 : ℝ) =
            ∑' n : ((Finset.range N : Set ℕ)ᶜ : Set ℕ), ‖x.1 n.1‖ ^ (2 : ℝ) := by
        rw [← tsum_subtype_eq_of_support_subset (s := (Finset.range N : Set ℕ)ᶜ)
          (f := fun n ↦ ‖(u - x).1 n‖ ^ (2 : ℝ))]
        · refine tsum_congr fun ⟨n, hn⟩ ↦ ?_
          have hnot : n ∉ Finset.range N := by simpa using hn
          rw [hterm n, ite_eq_right hnot]
        · intro n hn
          simp only [Function.mem_support, ne_eq] at hn
          rw [hterm n] at hn
          by_contra hmem
          have hmem' : n ∈ Finset.range N := by simpa using hmem
          simp [hmem'] at hn
      simp only [ENNReal.toReal_ofNat]
      rw [hcompl]
      linarith
    rw [htsum_eq, ENNReal.toReal_ofNat]
    have hnn : 0 ≤ ∑' n : ℕ, ‖x.1 n‖ ^ (2 : ℝ) - ∑ n ∈ Finset.range N, ‖x.1 n‖ ^ (2 : ℝ) := by
      have hle : ∑ n ∈ Finset.range N, ‖x.1 n‖ ^ (2 : ℝ) ≤ ∑' n : ℕ, ‖x.1 n‖ ^ (2 : ℝ) :=
        hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      linarith
    have hsqrt : (∑' n : ℕ, ‖x.1 n‖ ^ (2 : ℝ) -
        ∑ n ∈ Finset.range N, ‖x.1 n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < (ε ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow hnn hN (by norm_num)
    have hε_eq : (ε ^ 2) ^ (1 / 2 : ℝ) = ε := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
      norm_num
    rwa [hε_eq] at hsqrt
  exact ⟨u, hu_fin, hnorm_diff, hnorm_u⟩

/-- **Non-closed steps**: no step `dyadicStep m` is a closed embedding, because `finSuppEll2` is
dense in `dyadicStage (m + 1)` while `dyadicVec m ∉ dyadicStage m`. -/
theorem not_isClosedEmbedding_dyadicStep (m : ℕ) : ¬ IsClosedEmbedding (dyadicStep m) := by
  intro hcl
  have hmem_cl : (⟨dyadicVec m, dyadicVec_mem_dyadicStage_succ m⟩ : dyadicStage (m + 1)) ∈
      closure (range (dyadicStep m)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, hu_fin, hu_dist, _⟩ := exists_finSupp_approx (dyadicVec m) hε
    have hu_m : u ∈ dyadicStage m := Submodule.mem_sup_left hu_fin
    refine ⟨dyadicStep m ⟨u, hu_m⟩, ⟨⟨u, hu_m⟩, rfl⟩, ?_⟩
    change dist (dyadicVec m) u < ε
    rw [dist_comm, dist_eq_norm]
    exact hu_dist
  rw [hcl.isClosed_range.closure_eq] at hmem_cl
  obtain ⟨⟨z, hz⟩, hzeq⟩ := hmem_cl
  have hval : z = dyadicVec m := congr_arg Subtype.val hzeq
  exact dyadicVec_not_mem_dyadicStage m (hval ▸ hz)

private lemma dyadicUnion_seminorm_le_norm (p : Seminorm ℂ dyadicUnion)
    (hp_stage : ∀ m, Continuous (p.comp (dyadicIncl m).toLinearMap)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : dyadicUnion, p z ≤ C * ‖z‖ := by
  have hp0_ball : (p.comp (dyadicIncl 0).toLinearMap).ball 0 1 ∈ 𝓝 (0 : dyadicStage 0) :=
    Seminorm.ball_mem_nhds (hp_stage 0) one_pos
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hp0_ball
  refine ⟨2 / δ₀, by positivity, fun z ↦ ?_⟩
  obtain ⟨m, y, rfl⟩ := dyadicIncl_cover z
  have hp0_bound : ∀ u : dyadicStage 0, p (dyadicIncl 0 u) ≤ (2 / δ₀) * ‖u‖ := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let c : ℝ := (δ₀ / 2) / ‖u‖
      have hc_pos : 0 < c := by positivity
      have hscaled : (c : ℂ) • u ∈ Metric.ball (0 : dyadicStage 0) δ₀ := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
          div_mul_cancel₀ _ hu_pos.ne']
        linarith
      have hlt : p (dyadicIncl 0 ((c : ℂ) • u)) < 1 :=
        (p.comp (dyadicIncl 0).toLinearMap).mem_ball_zero.mp (hδ₀_sub hscaled)
      rw [map_smul, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at hlt
      have h1 : (δ₀ / 2) * p (dyadicIncl 0 u) ≤ ‖u‖ := by
        have := mul_le_mul_of_nonneg_right hlt.le hu_pos.le
        rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hu_pos.ne', one_mul] at this
      have h2 : p (dyadicIncl 0 u) ≤ (2 / δ₀) * ‖u‖ := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / δ₀)
        have hcancel : (2 / δ₀) * (δ₀ / 2) = 1 := by field_simp
        rwa [← mul_assoc, hcancel, one_mul] at hmul
      exact h2
  have happrox : ∀ ε > 0, p (dyadicIncl m y) ≤ (2 / δ₀) * ‖dyadicIncl m y‖ + ε := by
    intro ε hε
    have hcont_m : ContinuousAt (p.comp (dyadicIncl m).toLinearMap) y :=
      (hp_stage m).continuousAt
    rw [Metric.continuousAt_iff] at hcont_m
    obtain ⟨r, hr_pos, hr⟩ := hcont_m (ε / 2) (half_pos hε)
    let r' := min r (ε / (2 * (2 / δ₀)))
    have hr'_pos : 0 < r' := lt_min hr_pos (by positivity)
    obtain ⟨u, hu_fin, hu_dist, hu_le⟩ := exists_finSupp_approx y.1 hr'_pos
    let u0 : dyadicStage 0 := ⟨u, Submodule.mem_sup_left hu_fin⟩
    let um : dyadicStage m := ⟨u, Submodule.mem_sup_left hu_fin⟩
    have hdist_m : dist um y < r := by
      change dist u y.1 < r
      rw [dist_eq_norm]
      exact hu_dist.trans_le (min_le_left _ _)
    have hp_diff : |p (dyadicIncl m um) - p (dyadicIncl m y)| < ε / 2 := by
      have := hr hdist_m
      simpa [Real.dist_eq, Seminorm.comp_apply] using this
    have hval_eq : dyadicIncl m um = dyadicIncl 0 u0 := rfl
    have hu_bound : p (dyadicIncl m um) ≤ (2 / δ₀) * ‖u‖ := by
      rw [hval_eq]
      exact hp0_bound u0
    have hnorm_y : ‖u‖ ≤ ‖dyadicIncl m y‖ := hu_le
    have hle1 : p (dyadicIncl m y) - p (dyadicIncl m um) ≤ ε / 2 := by
      linarith [(abs_sub_lt_iff.mp hp_diff).2]
    have hle2 : (2 / δ₀) * ‖u‖ ≤ (2 / δ₀) * ‖dyadicIncl m y‖ :=
      mul_le_mul_of_nonneg_left hnorm_y (by positivity)
    linarith
  exact le_of_forall_pos_le_add happrox

private lemma dyadicUnion_exists_seminorm_ball_subset_of_isOpen_final {U : Set dyadicUnion}
    (hU : @IsOpen dyadicUnion
      (TauCeti.finalLocallyConvexTopology fun m ↦ (dyadicIncl m).toLinearMap.restrictScalars ℝ) U)
    {x : dyadicUnion} (hx : x ∈ U) :
    ∃ p : Seminorm ℂ dyadicUnion,
      (∀ m, Continuous (p.comp (dyadicIncl m).toLinearMap)) ∧
      p.ball 0 1 ⊆ (fun z : dyadicUnion ↦ x + z) ⁻¹' U := by
  let inclLin : ∀ m : ℕ, dyadicStage m →ₗ[ℂ] dyadicUnion :=
    fun m ↦ Submodule.inclusion (le_iSup dyadicStage m)
  have hU' : @IsOpen dyadicUnion
      (TauCeti.finalLocallyConvexTopology fun m ↦ (inclLin m).restrictScalars ℝ) U := by
    have heq : (fun m ↦ (dyadicIncl m).toLinearMap.restrictScalars ℝ) =
        fun m ↦ (inclLin m).restrictScalars ℝ := by
      funext m
      rfl
    rwa [heq] at hU
  let _ : TopologicalSpace dyadicUnion :=
    TauCeti.finalLocallyConvexTopology fun m ↦ (inclLin m).restrictScalars ℝ
  have : ContinuousSMul ℂ dyadicUnion :=
    TauCeti.FinalLocallyConvexTopology.continuousSMul inclLin
  have : PolynormableSpace ℂ dyadicUnion :=
    TauCeti.FinalLocallyConvexTopology.polynormableSpace inclLin
  have hshift : (fun z : dyadicUnion ↦ x + z) ⁻¹' U ∈ 𝓝 (0 : dyadicUnion) :=
    (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hU'.mem_nhds hx)
  obtain ⟨p, hp_cont, hp_sub⟩ :=
    (PolynormableSpace.hasBasis_zero_ball ℂ dyadicUnion).mem_iff.mp hshift
  refine ⟨p, ?_, hp_sub⟩
  exact (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff inclLin p).mp hp_cont

/-- **Exact topology identification**: the `ℓ²`-subspace norm topology on `dyadicUnion` coincides
with `TauCeti.finalLocallyConvexTopology` of the stage inclusions `dyadicIncl m`. -/
theorem dyadicUnion_topology_eq_final :
    (inferInstance : TopologicalSpace dyadicUnion) =
      TauCeti.finalLocallyConvexTopology fun m ↦ (dyadicIncl m).toLinearMap.restrictScalars ℝ := by
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_def]
    intro U hU_fin
    rw [isOpen_iff_mem_nhds]
    intro x hxU
    obtain ⟨p, hp_stage, hp_sub⟩ :=
      dyadicUnion_exists_seminorm_ball_subset_of_isOpen_final hU_fin hxU
    obtain ⟨C, hC, hp_le⟩ := dyadicUnion_seminorm_le_norm p hp_stage
    rw [Metric.mem_nhds_iff]
    refine ⟨1 / C, one_div_pos.mpr hC, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hp_lt : p (y - x) < 1 := by
      have h1 : p (y - x) ≤ C * ‖y - x‖ := hp_le (y - x)
      have h2 : C * ‖y - x‖ < C * (1 / C) := mul_lt_mul_of_pos_left hy hC
      rw [mul_one_div_cancel hC.ne'] at h2
      linarith
    have hmem : x + (y - x) ∈ U := hp_sub (p.mem_ball_zero.mpr hp_lt)
    rwa [add_sub_cancel] at hmem
  · exact (TauCeti.FinalLocallyConvexTopology.le_iff
      (fun m ↦ (dyadicIncl m).toLinearMap.restrictScalars ℝ) inferInstance).2 fun m ↦
      (dyadicIncl m).continuous

/-- **Failure of bounded regularity (sharpness of Schaefer Ch. II, 6.5 and Lemma C.1.6.1(2))**:
the closed ball of radius `2` in `dyadicUnion` is von Neumann bounded, yet is not contained in
`Set.range (dyadicIncl m)` for any `m : ℕ`. -/
theorem dyadicUnion_not_regular :
    ∃ B : Set dyadicUnion, IsVonNBounded ℂ B ∧
      ∀ m : ℕ, ∀ B_m : Set (dyadicStage m), IsVonNBounded ℂ B_m → ¬ B ⊆ dyadicIncl m '' B_m := by
  let B : Set dyadicUnion := Metric.closedBall 0 2
  refine ⟨B, NormedSpace.isVonNBounded_closedBall ℂ dyadicUnion 2, fun m B_m _ hsub ↦ ?_⟩
  have hnorm_v : ‖dyadicVec m‖ ≤ 2 := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp (dyadicVec m)]
    have hmap : Function.Injective (dyadicIdx m) :=
      fun k₁ k₂ h ↦ (dyadicIdx_injective_pair h).2
    have hsupp : Function.support (fun n : ℕ ↦ ‖(dyadicVec m).1 n‖ ^ (2 : ENNReal).toReal) ⊆
        range (dyadicIdx m) := by
      intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      by_contra hnot
      apply hn
      have h0 : (dyadicVec m).1 n = 0 := dyadicSeq_apply_not_mem_range m n hnot
      rw [h0, norm_zero, ENNReal.toReal_ofNat, Real.zero_rpow (by norm_num)]
    have htsum :
        ∑' n : ℕ, ‖(dyadicVec m).1 n‖ ^ (2 : ENNReal).toReal =
          ∑' k : ℕ, ((1 / 4 : ℝ) ^ k) := by
      rw [← hmap.tsum_eq hsupp]
      refine tsum_congr fun k ↦ ?_
      change ‖dyadicSeq m (dyadicIdx m k)‖ ^ (2 : ENNReal).toReal = _
      rw [dyadicSeq_apply_idx, ENNReal.toReal_ofNat]
      have hnorm : ‖((2 : ℝ)⁻¹ ^ k : ℂ)‖ = (2 : ℝ)⁻¹ ^ k := by
        rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnorm, Real.rpow_two, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [htsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    have hval : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
    rw [hval]
    have hle : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have hrpow : (4 / 3 : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hle (by norm_num)
    have htwo : ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    exact hrpow.trans_eq htwo
  have hv_mem : (⟨dyadicVec m, dyadicVec_mem_dyadicUnion m⟩ : dyadicUnion) ∈ B := by
    rw [mem_closedBall_zero_iff]
    exact hnorm_v
  obtain ⟨y, _, hy⟩ := hsub hv_mem
  have hval : y.1 = dyadicVec m := congr_arg Subtype.val hy
  exact dyadicVec_not_mem_dyadicStage m (hval ▸ y.2)

/-- **Closure-regularity of `dyadicUnion` (sharpness of Remark C.1.6.2)**: even though regularity
fails, every bounded subset `B ⊆ dyadicUnion` is contained in `closure (dyadicIncl 0 '' B_0)` for
a bounded subset `B_0 ⊆ dyadicStage 0`. -/
theorem dyadicUnion_closureRegular (B : Set dyadicUnion) (hB : IsVonNBounded ℂ B) :
    ∃ m : ℕ, ∃ B_m : Set (dyadicStage m),
      IsVonNBounded ℂ B_m ∧ B ⊆ closure (dyadicIncl m '' B_m) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp ((NormedSpace.isVonNBounded_iff ℂ).mp hB)
  refine ⟨0, Metric.closedBall (0 : dyadicStage 0) (max R 0),
    NormedSpace.isVonNBounded_closedBall ℂ (dyadicStage 0) (max R 0), fun x hxB ↦ ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, hu_fin, hu_dist, hu_le⟩ := exists_finSupp_approx x.1 hε
  let u0 : dyadicStage 0 := ⟨u, Submodule.mem_sup_left hu_fin⟩
  have hu0_mem : u0 ∈ Metric.closedBall (0 : dyadicStage 0) (max R 0) := by
    rw [mem_closedBall_zero_iff]
    exact hu_le.trans ((hR x hxB).trans (le_max_left R 0))
  refine ⟨dyadicIncl 0 u0, mem_image_of_mem _ hu0_mem, ?_⟩
  change dist x.1 u < ε
  rw [dist_comm, dist_eq_norm]
  exact hu_dist

/-- **Strong-dual isomorphism despite non-regularity**: by Bosch–Kučera–McKennon
(`isHomeomorph_strongDualPrecomp_iff_closureRegular`), the strong-dual precomposition map for
`dyadicUnion` is a homeomorphism (hence a linear topological isomorphism) even though bounded
regularity fails. -/
theorem dyadicUnion_isHomeomorph_strongDualPrecomp :
    IsHomeomorph (strongDualProjectiveLimit.precomp dyadicIncl dyadicIncl_comp_step) := by
  have hfinal : ∀ ψ : dyadicUnion →ₗ[ℂ] ℂ,
      (∀ m, Continuous (ψ ∘ dyadicIncl m)) → Continuous ψ := by
    intro ψ hψ
    have hcont : @Continuous dyadicUnion ℂ
        (TauCeti.finalLocallyConvexTopology fun m ↦ (dyadicIncl m).toLinearMap.restrictScalars ℝ)
        inferInstance ψ :=
      (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
        (fun m ↦ (dyadicIncl m).toLinearMap.restrictScalars ℝ) ψ).2 hψ
    rwa [← dyadicUnion_topology_eq_final] at hcont
  exact (isHomeomorph_strongDualPrecomp_iff_closureRegular
    dyadicIncl_comp_step dyadicIncl_injective dyadicIncl_cover hfinal).mpr
    dyadicUnion_closureRegular

end DyadicLp2Witness

end LocallyConvex
