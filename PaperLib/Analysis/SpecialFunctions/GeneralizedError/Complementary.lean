module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedError.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Complementary Generalized Error Functions, Tail Bounds, and Nazaroglu Sign Identity

Shifted and unshifted complementary generalized error functions $\hat{M}_n$, $M_n$,
$\hat{\Phi}^M$, and $\Phi^M$, with Gaussian integral representations, Cauchy--Pythagoras tail
bounds, ray limits, Nazaroglu's sign identity across all walls, and forward expansion of
$\Phi^E$ and $E_n$. All results hold under standard Lean axioms.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace GeneralizedError

/-! ### Span subspaces, orthogonal complement projections, and biorthogonal dual vectors -/

section SpanSubspace
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Subspace $\mathrm{Span}_{\mathbb{R}}\{v_i : i \in s\}$. -/
def spanSubspace (s : Finset ι) (v : ι → V) : Submodule ℝ V := Submodule.span ℝ (v '' (s : Set ι))

theorem spanSubspace_def (s : Finset ι) (v : ι → V) :
    spanSubspace s v = Submodule.span ℝ (v '' (s : Set ι)) := by rfl

@[simp, grind =]
theorem spanSubspace_empty (v : ι → V) :
    spanSubspace (∅ : Finset ι) v = ⊥ := by simp [spanSubspace]

private lemma mem_span {s : Finset ι} {v : ι → V} {i : ι} (hi : i ∈ s) :
    v i ∈ spanSubspace s v := Submodule.subset_span ⟨i, hi, rfl⟩

private lemma span_mono {s t : Finset ι} (hst : s ⊆ t) (v : ι → V) :
    spanSubspace s v ≤ spanSubspace t v := Submodule.span_mono (Set.image_mono hst)

private lemma span_le_iff {s : Finset ι} {v : ι → V} {U : Submodule ℝ V} :
    spanSubspace s v ≤ U ↔ ∀ i ∈ s, v i ∈ U := by
  simp [spanSubspace, Submodule.span_le, Set.subset_def]

private lemma mem_orth_iff {s : Finset ι} {v : ι → V} {x : V} :
    x ∈ (spanSubspace s v)ᗮ ↔ ∀ i ∈ s, ⟪v i, x⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i hi ↦ h (v i) (mem_span hi), fun h w hw ↦ ?_⟩
  refine Submodule.span_induction (by rintro _ ⟨i, hi, rfl⟩; exact h i hi) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hw

private lemma span_congr_smul {u : Finset ι} {v w : ι → V} {c : ι → ℝ}
    (hc : ∀ i ∈ u, c i ≠ 0) (hw : ∀ i ∈ u, w i = c i • v i) :
    spanSubspace u w = spanSubspace u v := by
  refine le_antisymm (span_le_iff.mpr fun i hi ↦ ?_) (span_le_iff.mpr fun i hi ↦ ?_)
  · rw [hw i hi]; exact Submodule.smul_mem _ _ (mem_span hi)
  · rw [show v i = (c i)⁻¹ • w i by rw [hw i hi, inv_smul_smul₀ (hc i hi)]]
    exact Submodule.smul_mem _ _ (mem_span hi)

end SpanSubspace

private lemma li_sub {ι V : Type*} [AddCommGroup V] [Module ℝ V] {s t : Finset ι} (hts : t ⊆ s)
    {v : ι → V} (hli : LinearIndependent ℝ (fun k : s ↦ v k.1)) :
    LinearIndependent ℝ (fun k : t ↦ v k.1) :=
  hli.comp (Set.inclusion hts) (Set.inclusion_injective hts)

section DualAndProj
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma star_congr {U W : Submodule ℝ V} (h : U = W) (x : V) :
    U.starProjection x = W.starProjection x := by subst h; rfl

/-- Orthogonal projection $w_{\perp s} = w - \mathrm{proj}_{\mathrm{Span}(v(s))}(w)$. -/
def projPerp (s : Finset ι) (v : ι → V) (w : V) : V := w - (spanSubspace s v).starProjection w

theorem projPerp_def (s : Finset ι) (v : ι → V) (w : V) :
    projPerp s v w = w - (spanSubspace s v).starProjection w := by rfl

private lemma projPerp_orth (s : Finset ι) (v : ι → V) (w : V) :
    projPerp s v w = (spanSubspace s v)ᗮ.starProjection w :=
  ((spanSubspace s v).starProjection_orthogonal_val w).symm

@[simp, grind =]
theorem projPerp_empty (v : ι → V) (w : V) : projPerp (∅ : Finset ι) v w = w := by simp [projPerp]

@[simp, grind =]
theorem projPerp_zero (s : Finset ι) (v : ι → V) : projPerp s v 0 = 0 := by simp [projPerp]

/-- Additivity of `projPerp`. -/
theorem projPerp_add (s : Finset ι) (v : ι → V) (x y : V) :
    projPerp s v (x + y) = projPerp s v x + projPerp s v y := by
  simp only [projPerp_orth, map_add]

/-- Homogeneity of `projPerp`. -/
theorem projPerp_smul (s : Finset ι) (v : ι → V) (c : ℝ) (x : V) :
    projPerp s v (c • x) = c • projPerp s v x := by simp only [projPerp_orth, map_smul]

@[simp, grind =]
theorem projPerp_idem (s : Finset ι) (v : ι → V) (w : V) :
    projPerp s v (projPerp s v w) = projPerp s v w := by
  simp only [projPerp_orth]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

/-- Orthogonality $\langle v_i, w_{\perp s} \rangle = 0$ for $i \in s$. -/
theorem inner_v_projPerp {s : Finset ι} {v : ι → V} {i : ι} (hi : i ∈ s) (w : V) :
    ⟪v i, projPerp s v w⟫ = 0 := by
  rw [real_inner_comm]
  exact (spanSubspace s v).starProjection_inner_eq_zero w (v i) (mem_span hi)

/-- Self-adjointness $\langle w_{\perp s}, x \rangle = \langle w, x_{\perp s} \rangle$. -/
theorem inner_projPerp_eq (s : Finset ι) (v : ι → V) (w x : V) :
    ⟪projPerp s v w, x⟫ = ⟪w, projPerp s v x⟫ := by
  simp only [projPerp_orth]; exact Submodule.inner_starProjection_left_eq_right _ w x

/-- Iterated orthogonal complement projection onto $\mathrm{Span}(v(s \cup t))^\perp$. -/
theorem projPerp_projPerp [DecidableEq ι] (s t : Finset ι) (v : ι → V) (w : V) :
    projPerp t (fun j ↦ projPerp s v (v j)) (projPerp s v w) = projPerp (s ∪ t) v w := by
  let U := spanSubspace s v
  let W := spanSubspace t (fun j ↦ projPerp s v (v j))
  let Z := spanSubspace (s ∪ t) v
  have hWU : W ≤ Uᗮ := span_le_iff.mpr fun j _ ↦ U.sub_starProjection_mem_orthogonal (v j)
  have hWZ : W ≤ Z := span_le_iff.mpr fun j hj ↦ Z.sub_mem
    (mem_span (Finset.mem_union_right s hj))
    (span_mono Finset.subset_union_left v (U.starProjection_apply_mem _))
  let p := projPerp t (fun j ↦ projPerp s v (v j)) (projPerp s v w)
  have hpU : p ∈ Uᗮ :=
    Uᗮ.sub_mem (U.sub_starProjection_mem_orthogonal w) (hWU (W.starProjection_apply_mem _))
  have hmem : w - p ∈ Z := by
    rw [show w - p = U.starProjection w + W.starProjection (projPerp s v w) by
      simp only [p, projPerp, U, W]; abel]
    exact Z.add_mem (span_mono Finset.subset_union_left v (U.starProjection_apply_mem _))
      (hWZ (W.starProjection_apply_mem _))
  have horth : w - (w - p) ∈ Zᗮ := by
    rw [sub_sub_cancel, mem_orth_iff]; intro k hk
    rcases Finset.mem_union.mp hk with hks | hkt
    · exact hpU (v k) (mem_span hks)
    · have hpW : p ∈ Wᗮ := W.sub_starProjection_mem_orthogonal (projPerp s v w)
      rw [show v k = U.starProjection (v k) + projPerp s v (v k) by simp [projPerp, U],
        inner_add_left, hpU _ (U.starProjection_apply_mem _), hpW _ (mem_span hkt), add_zero]
  change p = w - Z.starProjection w
  rw [Submodule.eq_starProjection_of_mem_orthogonal hmem horth, sub_sub_cancel]

/-- Biorthogonal dual vector $\tilde{v}_i \in \mathrm{Span}(v(s))$. -/
def biorthDualVec (s : Finset ι) (v : ι → V) (i : ι) : V :=
  by classical exact
    if i ∈ s then (‖projPerp (s.erase i) v (v i)‖ ^ 2)⁻¹ • projPerp (s.erase i) v (v i) else 0

theorem biorthDualVec_def [DecidableEq ι] (s : Finset ι) (v : ι → V) (i : ι) :
    biorthDualVec s v i =
      if i ∈ s then (‖projPerp (s.erase i) v (v i)‖ ^ 2)⁻¹ • projPerp (s.erase i) v (v i)
      else 0 := by
  have heq : @Finset.erase ι (Classical.decEq ι) s i = s.erase i := by ext; simp
  dsimp only [biorthDualVec]; rw [heq]; split_ifs <;> rfl

@[simp, grind =]
theorem biorthDualVec_empty (v : ι → V) (i : ι) : biorthDualVec (∅ : Finset ι) v i = 0 := by
  simp [biorthDualVec]

/-- Outside $s$, `biorthDualVec s v i` vanishes. -/
theorem biorthDualVec_of_notMem {s : Finset ι} (v : ι → V) {i : ι} (hi : i ∉ s) :
    biorthDualVec s v i = 0 := by simp [biorthDualVec, hi]

/-- Membership `biorthDualVec s v i ∈ spanSubspace s v`. -/
theorem biorthDualVec_mem_spanSubspace (s : Finset ι) (v : ι → V) (i : ι) :
    biorthDualVec s v i ∈ spanSubspace s v := by
  classical
  rw [biorthDualVec_def]; split_ifs with hi
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (mem_span hi)
      (span_mono (Finset.erase_subset i s) v (Submodule.starProjection_apply_mem _ _)))
  · exact Submodule.zero_mem _

/-- Off-diagonal orthogonality $\langle \tilde{v}_i, v_j \rangle = 0$ for $j \in s$, $i \ne j$. -/
theorem inner_biorthDualVec_of_ne {s : Finset ι} {v : ι → V} {i j : ι} (hj : j ∈ s) (hne : i ≠ j) :
    ⟪biorthDualVec s v i, v j⟫ = 0 := by
  classical
  rw [biorthDualVec_def]; split_ifs with hi
  · rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (v j),
      inner_v_projPerp (Finset.mem_erase.mpr ⟨hne.symm, hj⟩), mul_zero]
  · simp

/-- Diagonal normalization $\langle \tilde{v}_i, v_i \rangle = 1$ under linear independence. -/
theorem inner_biorthDualVec_self {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun k : s ↦ v k.1)) {i : ι} (hi : i ∈ s) :
    ⟪biorthDualVec s v i, v i⟫ = 1 := by
  classical
  have hli_on : LinearIndepOn ℝ v (s : Set ι) := hli
  have hpne : projPerp (s.erase i) v (v i) ≠ 0 := fun h0 ↦ hli_on.notMem_span hi (by
    have hm : v i ∈ spanSubspace (s.erase i) v := by
      rw [sub_eq_zero.mp h0]; exact Submodule.starProjection_apply_mem _ _
    simpa [spanSubspace, Finset.coe_erase] using hm)
  rw [biorthDualVec_def, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
  set p := projPerp (s.erase i) v (v i)
  have hpin : ⟪p, v i⟫ = ‖p‖ ^ 2 :=
    calc ⟪p, v i⟫ = ⟪projPerp (s.erase i) v p, v i⟫ := by rw [projPerp_idem]
      _ = ‖p‖ ^ 2 := by rw [inner_projPerp_eq, real_inner_self_eq_norm_sq]
  rw [inner_smul_left, RCLike.conj_to_real, hpin,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hpne))]

/-- Biorthogonality $\langle \tilde{v}_i, v_j \rangle = \delta_{i j}$ for $i, j \in s$. -/
theorem inner_biorthDualVec_eq_ite [DecidableEq ι] {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun k : s ↦ v k.1)) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    ⟪biorthDualVec s v i, v j⟫ = if i = j then 1 else 0 := by
  split_ifs with hij
  exacts [hij ▸ inner_biorthDualVec_self hli hi, inner_biorthDualVec_of_ne hj hij]

private lemma eq_biorthDualVec_of_mem_inner [DecidableEq ι] {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun k : s ↦ v k.1)) {i : ι} (hi : i ∈ s) {u : V}
    (hu : u ∈ spanSubspace s v) (hin : ∀ j ∈ s, ⟪u, v j⟫ = if i = j then 1 else 0) :
    u = biorthDualVec s v i := by
  have ho : u - biorthDualVec s v i ∈ (spanSubspace s v)ᗮ := mem_orth_iff.mpr fun j hj ↦ by
    rw [real_inner_comm, inner_sub_left, hin j hj, inner_biorthDualVec_eq_ite hli hi hj, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (ho _ (Submodule.sub_mem _ hu (biorthDualVec_mem_spanSubspace s v i))))

/-- Dual-coordinate expansion of `starProjection` onto `spanSubspace s v`. -/
theorem starProjection_spanSubspace_eq_sum {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun k : s ↦ v k.1)) (x : V) :
    (spanSubspace s v).starProjection x = ∑ i ∈ s, ⟪biorthDualVec s v i, x⟫ • v i := by
  classical
  set w := (spanSubspace s v).starProjection x
  have hwm : w ∈ Submodule.span ℝ (Set.range fun k : s ↦ v k.1) := by
    rw [← show v '' (s : Set ι) = Set.range fun k : s ↦ v k.1 by ext; simp]
    exact Submodule.starProjection_apply_mem _ x
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwm with ⟨c, hc⟩
  have hce : ∀ k : s, c k = ⟪biorthDualVec s v k.1, x⟫ := fun k ↦ by
    have hin : ⟪biorthDualVec s v k.1, w⟫ = c k := by
      rw [← hc, inner_sum]
      have ht : ∀ j : s, ⟪biorthDualVec s v k.1, c j • v j.1⟫ = if k = j then c j else 0 :=
        fun j ↦ by
          rw [inner_smul_right, inner_biorthDualVec_eq_ite hli k.2 j.2, ← Subtype.ext_iff]
          split_ifs <;> simp
      rw [Finset.sum_congr rfl fun j _ ↦ ht j, Finset.sum_ite_eq Finset.univ k]; simp
    rw [← hin, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (biorthDualVec_mem_spanSubspace s v k.1)]
  rw [← hc, ← Finset.sum_attach s]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hce k]

/-- Subfamily dual vector compatibility via orthogonal complement projection. -/
theorem biorthDualVec_subset_eq_projPerp [DecidableEq ι] {s t : Finset ι} (hts : t ⊆ s)
    {v : ι → V} (hli : LinearIndependent ℝ (fun k : s ↦ v k.1)) {i : ι} (hi : i ∈ t) :
    biorthDualVec t v i = projPerp (s \ t) (biorthDualVec s v) (biorthDualVec s v i) := by
  symm; let u := projPerp (s \ t) (biorthDualVec s v) (biorthDualVec s v i)
  have hsub : spanSubspace (s \ t) (biorthDualVec s v) ≤ spanSubspace s v :=
    span_le_iff.mpr fun j _ ↦ biorthDualVec_mem_spanSubspace s v j
  have hu_s : u ∈ spanSubspace s v := Submodule.sub_mem _
    (biorthDualVec_mem_spanSubspace s v i) (hsub (Submodule.starProjection_apply_mem _ _))
  have hu_t : u ∈ spanSubspace t v := by
    have hexp : u = ∑ k ∈ t, ⟪biorthDualVec s v k, u⟫ • v k := by
      nth_rw 1 [← Submodule.starProjection_eq_self_iff.mpr hu_s]
      rw [starProjection_spanSubspace_eq_sum hli]
      exact (Finset.sum_subset hts fun k hks hkt ↦ by
        rw [inner_v_projPerp (Finset.mem_sdiff.mpr ⟨hks, hkt⟩), zero_smul]).symm
    rw [hexp]; exact Submodule.sum_mem _ fun k hkt ↦ Submodule.smul_mem _ _ (mem_span hkt)
  refine eq_biorthDualVec_of_mem_inner (li_sub hts hli) hi hu_t fun k hkt ↦ ?_
  have hvk : v k ∈ (spanSubspace (s \ t) (biorthDualVec s v))ᗮ := mem_orth_iff.mpr fun j hj ↦
    inner_biorthDualVec_of_ne (hts hkt) fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hkt)
  have hw0 :
      ⟪(spanSubspace (s \ t) (biorthDualVec s v)).starProjection (biorthDualVec s v i), v k⟫ =
        0 :=
    hvk _ (Submodule.starProjection_apply_mem _ _)
  change ⟪biorthDualVec s v i - _, v k⟫ = _
  rw [inner_sub_left, hw0, sub_zero, inner_biorthDualVec_eq_ite hli (hts hi) (hts hkt)]

end DualAndProj

private lemma li_colVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    LinearIndependent ℝ (fun k : (Finset.univ : Finset (Fin n)) ↦ colVec M k.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : M.mulVec (fun j ↦ c ⟨j, Finset.mem_univ j⟩) = 0 := by
    ext r; simpa [Matrix.mulVec, dotProduct, mul_comm] using
      congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp r) hc
  have hinv := congr_arg M⁻¹.mulVec hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  exact fun k ↦ congr_fun hinv k.1

private lemma span_univ_colVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    spanSubspace Finset.univ (colVec M) = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hx : x = ∑ k : Fin n, (M⁻¹.mulVec x.ofLp k) • colVec M k := PiLp.ext fun r ↦ by
    have hm : (M.mulVec (M⁻¹.mulVec x.ofLp)) r = x.ofLp r := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hm.symm
  rw [hx]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (mem_span (Finset.mem_univ k))

/-- Dual vectors of columns of an invertible matrix $\mathcal{M}$ are
$(\mathcal{M}^{-1})^T$ columns. -/
theorem biorthDualVec_univ_colVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (i : Fin n) : biorthDualVec Finset.univ (colVec M) i = colVec M⁻¹.transpose i := by
  symm; refine eq_biorthDualVec_of_mem_inner (li_colVec hM) (Finset.mem_univ i)
    (by rw [span_univ_colVec hM]; trivial) fun j _ ↦ ?_
  rw [inner_colVec_eq_mulVec, Matrix.transpose_transpose,
    show (colVec M j).ofLp = fun k ↦ M k j from funext (colVec_ofLp_apply M j)]
  change (M⁻¹ * M) i j = if i = j then 1 else 0
  rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_apply]

/-- Inner product $\langle \tilde{\mathfrak{m}}_i, x \rangle = (\mathcal{M}^{-1} x)_i$. -/
theorem inner_biorthDualVec_univ_colVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪biorthDualVec Finset.univ (colVec M) i, x⟫ = (M⁻¹.mulVec x.ofLp) i := by
  rw [biorthDualVec_univ_colVec hM, inner_colVec_eq_mulVec, Matrix.transpose_transpose]

/-! ### Shifted and unshifted complementary generalized error functions & integral formulas -/

section DefsAndIntegrals
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Shifted boosted complementary generalized error function $\hat{\Phi}^M(s; v; x; b)$. -/
def shiftedBoostedComplementaryErf (s : Finset ι) (v : ι → V) (x b : V) : ℝ :=
  by classical exact
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * boostedErf t v x *
      ∏ j ∈ s \ t, realSign ⟪biorthDualVec s v j, x - b⟫

theorem shiftedBoostedComplementaryErf_def [DecidableEq ι] (s : Finset ι) (v : ι → V) (x b : V) :
    shiftedBoostedComplementaryErf s v x b =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * boostedErf t v x *
        ∏ j ∈ s \ t, realSign ⟪biorthDualVec s v j, x - b⟫ := by
  classical
  rw [shiftedBoostedComplementaryErf]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1; exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl

@[simp, grind =]
theorem shiftedBoostedComplementaryErf_empty (v : ι → V) (x b : V) :
    shiftedBoostedComplementaryErf (∅ : Finset ι) v x b = 1 := by
  simp [shiftedBoostedComplementaryErf]

/-- Unshifted boosted complementary generalized error function $\Phi^M(s; v; x)$. -/
def boostedComplementaryErf (s : Finset ι) (v : ι → V) (x : V) : ℝ :=
  shiftedBoostedComplementaryErf s v x 0

theorem boostedComplementaryErf_def (s : Finset ι) (v : ι → V) (x : V) :
    boostedComplementaryErf s v x = shiftedBoostedComplementaryErf s v x 0 := by rfl

@[simp, grind =]
theorem boostedComplementaryErf_empty (v : ι → V) (x : V) :
    boostedComplementaryErf (∅ : Finset ι) v x = 1 := by simp [boostedComplementaryErf]

omit [FiniteDimensional ℝ V] in
private lemma int_exp_prod {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
    (t : Finset ι) (v : ι → V) (x : V) :
    Integrable (fun y : EuclideanSpace ℝ κ ↦
      Real.exp (-Real.pi * ‖y‖ ^ 2) * ∏ i ∈ t, realSign ⟪v i, x + b.repr.symm y⟫) := by
  have hm : Measurable realSign := by
    rw [funext realSign_def]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  refine Integrable.mono' integrable_exp_neg_pi_norm_sq
    (integrable_exp_neg_pi_norm_sq.aestronglyMeasurable.mul
      (Finset.measurable_prod t fun i _ ↦ hm.comp (Continuous.measurable
        (continuous_const.inner
          (continuous_const.add b.repr.symm.continuous)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a u _ ih => rw [Finset.prod_cons, abs_mul]; exact (mul_le_mul (abs_realSign_le_one _)
      ih (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Gaussian integral representation of `shiftedBoostedComplementaryErf`. -/
theorem shiftedBoostedComplementaryErf_eq_integral {κ : Type*} [Fintype κ]
    (b_basis : OrthonormalBasis κ ℝ V) (s : Finset ι) (v : ι → V) (x b : V) :
    shiftedBoostedComplementaryErf s v x b =
      ∫ y : EuclideanSpace ℝ κ, Real.exp (-Real.pi * ‖y‖ ^ 2) *
        ∏ k ∈ s, (realSign ⟪v k, x + b_basis.repr.symm y⟫ -
          realSign ⟪biorthDualVec s v k, x - b⟫) := by
  classical
  have hexp : ∀ y : EuclideanSpace ℝ κ,
      Real.exp (-Real.pi * ‖y‖ ^ 2) *
          (∏ k ∈ s, (realSign ⟪v k, x + b_basis.repr.symm y⟫ -
            realSign ⟪biorthDualVec s v k, x - b⟫)) =
        ∑ t ∈ s.powerset, ((-1 : ℝ) ^ (s.card - t.card) *
            ∏ j ∈ s \ t, realSign ⟪biorthDualVec s v j, x - b⟫) *
          (Real.exp (-Real.pi * ‖y‖ ^ 2) * ∏ k ∈ t, realSign ⟪v k, x + b_basis.repr.symm y⟫) := by
    intro y; rw [show (∏ k ∈ s, (realSign ⟪v k, x + b_basis.repr.symm y⟫ -
          realSign ⟪biorthDualVec s v k, x - b⟫)) =
        ∏ k ∈ s, (realSign ⟪v k, x + b_basis.repr.symm y⟫ +
          (-realSign ⟪biorthDualVec s v k, x - b⟫)) from
        Finset.prod_congr rfl fun _ _ ↦ sub_eq_add_neg _ _,
      Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.prod_neg, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht)]; ring
  simp_rw [hexp]; rw [integral_finsetSum _ fun t _ ↦ (int_exp_prod b_basis t v x).const_mul _,
    shiftedBoostedComplementaryErf_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_const_mul, ← boostedErf_eq_integral_orthonormalBasis b_basis t v x]; ring

/-- Unshifted-coordinate Gaussian integral representation of `shiftedBoostedComplementaryErf`. -/
theorem shiftedBoostedComplementaryErf_eq_integral_sub {κ : Type*} [Fintype κ]
    (b_basis : OrthonormalBasis κ ℝ V) (s : Finset ι) (v : ι → V) (x b : V) :
    shiftedBoostedComplementaryErf s v x b =
      ∫ z : EuclideanSpace ℝ κ, Real.exp (-Real.pi * ‖b_basis.repr x - z‖ ^ 2) *
        ∏ k ∈ s, (realSign ⟪v k, b_basis.repr.symm z⟫ - realSign ⟪biorthDualVec s v k, x - b⟫) := by
  rw [shiftedBoostedComplementaryErf_eq_integral b_basis]; symm
  rw [← integral_add_left_eq_self _ (b_basis.repr x)]; congr 1; ext y
  rw [show b_basis.repr x - (b_basis.repr x + y) = -y by abel, norm_neg, map_add,
    LinearIsometryEquiv.symm_apply_apply]

/-- Gaussian integral representation of `boostedComplementaryErf`. -/
theorem boostedComplementaryErf_eq_integral {κ : Type*} [Fintype κ]
    (b_basis : OrthonormalBasis κ ℝ V) (s : Finset ι) (v : ι → V) (x : V) :
    boostedComplementaryErf s v x =
      ∫ y : EuclideanSpace ℝ κ, Real.exp (-Real.pi * ‖y‖ ^ 2) *
        ∏ k ∈ s, (realSign ⟪v k, x + b_basis.repr.symm y⟫ - realSign ⟪biorthDualVec s v k, x⟫) := by
  simpa [boostedComplementaryErf] using shiftedBoostedComplementaryErf_eq_integral b_basis s v x 0

end DefsAndIntegrals

/-- Shifted matrix complementary generalized error function $\hat{M}_n(\mathcal{M}; u; b)$. -/
def shiftedComplementaryErf (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  shiftedBoostedComplementaryErf Finset.univ (colVec M) u b

theorem shiftedComplementaryErf_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u b : EuclideanSpace ℝ (Fin n)) :
    shiftedComplementaryErf n M u b = shiftedBoostedComplementaryErf Finset.univ (colVec M) u b :=
  by rfl

@[simp, grind =]
theorem shiftedComplementaryErf_zero (M : Matrix (Fin 0) (Fin 0) ℝ)
    (u b : EuclideanSpace ℝ (Fin 0)) : shiftedComplementaryErf 0 M u b = 1 := by
  simp [shiftedComplementaryErf, Finset.univ_eq_empty]

/-- Unshifted matrix complementary generalized error function $M_n(\mathcal{M}; u)$. -/
def complementaryErf (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  boostedComplementaryErf Finset.univ (colVec M) u

theorem complementaryErf_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    complementaryErf n M u = boostedComplementaryErf Finset.univ (colVec M) u := by rfl

@[simp, grind =]
theorem complementaryErf_zero (M : Matrix (Fin 0) (Fin 0) ℝ) (u : EuclideanSpace ℝ (Fin 0)) :
    complementaryErf 0 M u = 1 := by simp [complementaryErf, Finset.univ_eq_empty]

/-- Gaussian integral representation of $M_n(\mathcal{M}; u)$ for invertible $\mathcal{M}$. -/
theorem complementaryErf_eq_integral {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (u : EuclideanSpace ℝ (Fin n)) :
    complementaryErf n M u =
      ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-Real.pi * ‖u - x‖ ^ 2) *
        ∏ k : Fin n, (realSign ⟪colVec M k, x⟫ - realSign ((M⁻¹.mulVec u.ofLp) k)) := by
  let b₀ := EuclideanSpace.basisFun (Fin n) ℝ
  have hr : ∀ y : EuclideanSpace ℝ (Fin n), b₀.repr y = y := fun _ ↦ PiLp.ext fun _ ↦ rfl
  have hs : ∀ y : EuclideanSpace ℝ (Fin n), b₀.repr.symm y = y :=
    fun y ↦ b₀.repr.symm_apply_eq.mpr (hr y).symm
  rw [complementaryErf_def, boostedComplementaryErf_def,
    shiftedBoostedComplementaryErf_eq_integral_sub b₀]; congr 1; ext x
  simp [hr, hs, inner_biorthDualVec_univ_colVec hM]

/-! ### Rank-1 evaluation in terms of `TauCeti.Real.erfc` -/

private lemma erf_sub_sgn (t : ℝ) :
    TauCeti.Real.erf (Real.sqrt Real.pi * t) - realSign t =
      -realSign t * TauCeti.Real.erfc (Real.sqrt Real.pi * |t|) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht, abs_of_neg ht, TauCeti.Real.erfc_def,
      show Real.sqrt Real.pi * t = -(Real.sqrt Real.pi * (-t)) by ring,
      TauCeti.Real.erf_neg]; ring
  · simp [TauCeti.Real.erf_zero]
  · rw [realSign_of_pos ht, abs_of_pos ht, TauCeti.Real.erfc_def]; ring

/-- Singleton evaluation of `boostedComplementaryErf` on $v_i \ne 0$. -/
theorem boostedComplementaryErf_singleton {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (i : ι) (v : ι → V) (hv : v i ≠ 0) (x : V) :
    boostedComplementaryErf {i} v x =
      -realSign ⟪v i, x⟫ * TauCeti.Real.erfc (Real.sqrt Real.pi * (|⟪v i, x⟫| / ‖v i‖)) := by
  classical
  have hn : 0 < ‖v i‖ := norm_pos_iff.mpr hv
  have hsgn : realSign ⟪biorthDualVec {i} v i, x⟫ = realSign (⟪v i, x⟫ / ‖v i‖) := by
    rw [show biorthDualVec {i} v i = (‖v i‖ ^ 2)⁻¹ • v i by rw [biorthDualVec_def]; simp,
      inner_smul_left, RCLike.conj_to_real, realSign_mul_pos_left (inv_pos.mpr (pow_pos hn 2)),
      div_eq_inv_mul, realSign_mul_pos_left (inv_pos.mpr hn)]
  rw [boostedComplementaryErf_def, shiftedBoostedComplementaryErf_def,
    show ({i} : Finset ι).powerset = {∅, {i}} by ext; simp [Finset.subset_singleton_iff],
    Finset.sum_pair (Finset.empty_ne_singleton i)]
  simp only [Finset.card_empty, Finset.card_singleton, tsub_zero, tsub_self, pow_one, pow_zero,
    boostedErf_empty, Finset.sdiff_empty, Finset.prod_singleton, sub_zero, Finset.sdiff_self,
    Finset.prod_empty, mul_one, one_mul]
  rw [hsgn, boostedErf_singleton i v hv x,
    show -1 * realSign (⟪v i, x⟫ / ‖v i‖) +
        TauCeti.Real.erf (Real.sqrt Real.pi * (⟪v i, x⟫ / ‖v i‖)) =
      TauCeti.Real.erf (Real.sqrt Real.pi * (⟪v i, x⟫ / ‖v i‖)) -
        realSign (⟪v i, x⟫ / ‖v i‖) by ring,
    erf_sub_sgn, abs_div, abs_of_pos hn, div_eq_inv_mul, realSign_mul_pos_left (inv_pos.mpr hn)]

/-- Rank-$1$ evaluation $M_1(\mathcal{M}; u) =
-\mathrm{sgn}(\mathcal{M}_{00})\,\mathrm{sgn}(u_0)\,\mathrm{erfc}(\sqrt{\pi}\,|u_0|)$. -/
theorem complementaryErf_one (M : Matrix (Fin 1) (Fin 1) ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    complementaryErf 1 M u = -realSign (M 0 0) * realSign (u.ofLp 0) *
      TauCeti.Real.erfc (Real.sqrt Real.pi * |u.ofLp 0|) := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
  rw [complementaryErf_def, huniv]
  by_cases hM : M 0 0 = 0
  · have hv0 : colVec M 0 = 0 := PiLp.ext fun k ↦ by fin_cases k; simp [hM]
    have hd0 : biorthDualVec {0} (colVec M) 0 = 0 := by rw [biorthDualVec_def]; simp [hv0]
    have he0 : boostedErf {0} (colVec M) u = 0 := by
      rw [← huniv, boostedErf_univ_colVec, generalizedErf_one, hM, realSign_zero, zero_mul]
    rw [boostedComplementaryErf_def, shiftedBoostedComplementaryErf_def,
      show ({0} : Finset (Fin 1)).powerset = {∅, {0}} by ext; simp [Finset.subset_singleton_iff],
      Finset.sum_pair (Finset.empty_ne_singleton 0)]
    simp [hM, hd0, he0]
  · have hv : colVec M 0 ≠ 0 := fun h0 ↦ hM (by simpa using congr_arg (fun x ↦ x.ofLp 0) h0)
    rw [boostedComplementaryErf_singleton 0 (colVec M) hv u,
      show ⟪colVec M 0, u⟫ = M 0 0 * u.ofLp 0 by
        simp [inner_colVec_eq_mulVec, Matrix.mulVec, dotProduct],
      show ‖colVec M 0‖ = |M 0 0| by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs],
      realSign_mul, abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hM)]; ring

/-- Rank-$1$ evaluation for $\mathcal{M}_{00} > 0$. -/
theorem complementaryErf_one_of_pos {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : 0 < M 0 0)
    (u : EuclideanSpace ℝ (Fin 1)) :
    complementaryErf 1 M u =
      -realSign (u.ofLp 0) * TauCeti.Real.erfc (Real.sqrt Real.pi * |u.ofLp 0|) := by
  rw [complementaryErf_one, realSign_of_pos hM]; ring

/-! ### Symmetries, origin evaluation, invariance, and orthogonal block factorization -/

section Symmetries
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Joint parity of `shiftedBoostedComplementaryErf` under $(x, b) \mapsto (-x, -b)$. -/
theorem shiftedBoostedComplementaryErf_neg (s : Finset ι) (v : ι → V) (x b : V) :
    shiftedBoostedComplementaryErf s v (-x) (-b) =
      (-1 : ℝ) ^ s.card * shiftedBoostedComplementaryErf s v x b := by
  let b₀ := stdOrthonormalBasis ℝ V
  rw [shiftedBoostedComplementaryErf_eq_integral b₀, shiftedBoostedComplementaryErf_eq_integral b₀,
    ← integral_neg_eq_self, ← integral_const_mul]; congr 1; ext y
  have hs : ∀ k ∈ s,
      realSign ⟪v k, -x + b₀.repr.symm (-y)⟫ - realSign ⟪biorthDualVec s v k, -x - -b⟫ =
        -(realSign ⟪v k, x + b₀.repr.symm y⟫ - realSign ⟪biorthDualVec s v k, x - b⟫) :=
    fun k _ ↦ by
      rw [show -x + b₀.repr.symm (-y) = -(x + b₀.repr.symm y) by rw [map_neg]; abel,
        show -x - -b = -(x - b) by abel, inner_neg_right, inner_neg_right,
        realSign_neg, realSign_neg]; ring
  rw [norm_neg, Finset.prod_congr rfl hs, Finset.prod_neg]; ring

/-- Parity of `boostedComplementaryErf`. -/
theorem boostedComplementaryErf_neg (s : Finset ι) (v : ι → V) (x : V) :
    boostedComplementaryErf s v (-x) = (-1 : ℝ) ^ s.card * boostedComplementaryErf s v x := by
  simpa [boostedComplementaryErf] using shiftedBoostedComplementaryErf_neg s v x 0

/-- Diagonal evaluation $\hat{\Phi}^M(s; v; x; x) = \Phi^E(s; v; x)$. -/
theorem shiftedBoostedComplementaryErf_self (s : Finset ι) (v : ι → V) (x : V) :
    shiftedBoostedComplementaryErf s v x x = boostedErf s v x := by
  classical
  rw [shiftedBoostedComplementaryErf_def, Finset.sum_eq_single s]
  · simp
  · intro t ht hts
    rcases Finset.exists_of_ssubset (ssubset_of_subset_of_ne (Finset.mem_powerset.mp ht) hts)
      with ⟨j, hjs, hjt⟩
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hjs, hjt⟩) (by simp), mul_zero]
  · exact fun hs ↦ (hs (Finset.mem_powerset.mpr Subset.rfl)).elim

/-- At the origin, `boostedComplementaryErf` equals `boostedErf`. -/
theorem boostedComplementaryErf_apply_zero (s : Finset ι) (v : ι → V) :
    boostedComplementaryErf s v 0 = boostedErf s v 0 := shiftedBoostedComplementaryErf_self s v 0

/-- Positive rescaling invariance of `shiftedBoostedComplementaryErf`. -/
theorem shiftedBoostedComplementaryErf_congr_smul_pos {s : Finset ι} {v w : ι → V} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 < c i) (hw : ∀ i ∈ s, w i = c i • v i) (x b : V) :
    shiftedBoostedComplementaryErf s w x b = shiftedBoostedComplementaryErf s v x b := by
  classical
  let b₀ := stdOrthonormalBasis ℝ V
  rw [shiftedBoostedComplementaryErf_eq_integral b₀, shiftedBoostedComplementaryErf_eq_integral b₀]
  congr 1; ext y; congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_; congr 1
  · rw [hw k hk, inner_smul_left, RCLike.conj_to_real, realSign_mul_pos_left (hc k hk)]
  · have hspan := span_congr_smul (fun i hi ↦ (hc i (Finset.erase_subset k s hi)).ne')
      (fun i hi ↦ hw i (Finset.erase_subset k s hi))
    set p := projPerp (s.erase k) v (v k)
    have hproj : projPerp (s.erase k) w (w k) = c k • p := by
      dsimp only [p, projPerp]; rw [star_congr hspan, hw k hk, map_smul, smul_sub]
    rw [biorthDualVec_def, biorthDualVec_def, ite_eq_left_iff.mpr fun h ↦ (h hk).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hk).elim, hproj, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hc k hk), mul_pow, mul_inv_rev, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [show (‖p‖ ^ 2)⁻¹ * (c k ^ 2)⁻¹ * (c k * ⟪p, x - b⟫) =
        (c k)⁻¹ * ((‖p‖ ^ 2)⁻¹ * ⟪p, x - b⟫) by field_simp [(hc k hk).ne'],
      realSign_mul_pos_left (inv_pos.mpr (hc k hk))]

/-- Reindexing invariance of `shiftedBoostedComplementaryErf`. -/
theorem shiftedBoostedComplementaryErf_map {ι' : Type*} (f : ι ↪ ι') (s : Finset ι)
    (v : ι' → V) (x b : V) :
    shiftedBoostedComplementaryErf (s.map f) v x b =
      shiftedBoostedComplementaryErf s (v ∘ f) x b := by
  classical
  let b₀ := stdOrthonormalBasis ℝ V
  rw [shiftedBoostedComplementaryErf_eq_integral b₀, shiftedBoostedComplementaryErf_eq_integral b₀]
  congr 1; ext y; rw [Finset.prod_map]; congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_; congr 2
  have he : (s.map f).erase (f k) = (s.erase k).map f := by
    ext j; simp only [Finset.mem_erase, Finset.mem_map, ne_eq]
    exact ⟨fun ⟨hne, i, hi, hfi⟩ ↦ ⟨i, ⟨fun h ↦ hne (hfi ▸ congr_arg f h), hi⟩, hfi⟩,
      fun ⟨i, ⟨hik, hi⟩, hfi⟩ ↦ ⟨fun hj ↦ hik (f.injective (hfi.trans hj)), i, hi, hfi⟩⟩
  have hsp : spanSubspace ((s.erase k).map f) v = spanSubspace (s.erase k) (v ∘ f) := by
    rw [spanSubspace, spanSubspace]; congr 1; ext z; simp
  have hp : projPerp ((s.map f).erase (f k)) v (v (f k)) =
      projPerp (s.erase k) (v ∘ f) ((v ∘ f) k) := by
    rw [he, projPerp, projPerp, star_congr hsp]; rfl
  rw [biorthDualVec_def, biorthDualVec_def,
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_map.mpr ⟨k, hk, rfl⟩)).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hk).elim, hp]

private lemma map_biorthDualVec_iso {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (f : V →ₗᵢ[ℝ] W) (s : Finset ι) (v : ι → V) (i : ι) :
    biorthDualVec s (f ∘ v) i = f (biorthDualVec s v i) := by
  classical
  rw [biorthDualVec_def, biorthDualVec_def]; split_ifs with hi
  · have hsp : spanSubspace (s.erase i) (f ∘ v) =
        (spanSubspace (s.erase i) v).map f.toLinearMap := by
      rw [spanSubspace, spanSubspace, Submodule.map_span, ← Set.image_comp]; rfl
    have hp : projPerp (s.erase i) (f ∘ v) ((f ∘ v) i) = f (projPerp (s.erase i) v (v i)) := by
      rw [projPerp, projPerp, star_congr hsp, f.map_sub, f.map_starProjection]; rfl
    rw [hp, f.norm_map, f.map_smul]
  · simp

/-- Isometric invariance of `shiftedBoostedComplementaryErf`. -/
theorem shiftedBoostedComplementaryErf_isometry {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (f : V →ₗᵢ[ℝ] W) (s : Finset ι)
    (v : ι → V) (x b : V) :
    shiftedBoostedComplementaryErf s (f ∘ v) (f x) (f b) =
      shiftedBoostedComplementaryErf s v x b := by
  classical
  rw [shiftedBoostedComplementaryErf_def, shiftedBoostedComplementaryErf_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [boostedErf_isometry]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [map_biorthDualVec_iso, ← f.map_sub, f.inner_map_map]

/-- Isometric invariance of `boostedComplementaryErf`. -/
theorem boostedComplementaryErf_isometry {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (f : V →ₗᵢ[ℝ] W) (s : Finset ι)
    (v : ι → V) (x : V) :
    boostedComplementaryErf s (f ∘ v) (f x) = boostedComplementaryErf s v x := by
  simpa [boostedComplementaryErf] using shiftedBoostedComplementaryErf_isometry f s v x 0

/-- Dependence of `shiftedBoostedComplementaryErf` on $(x, b)$ only via
$\langle v_i, \cdot \rangle$. -/
theorem shiftedBoostedComplementaryErf_eq_of_inner_eq {s : Finset ι} {v : ι → V} {x x' b b' : V}
    (hx : ∀ i ∈ s, ⟪v i, x⟫ = ⟪v i, x'⟫) (hb : ∀ i ∈ s, ⟪v i, b⟫ = ⟪v i, b'⟫) :
    shiftedBoostedComplementaryErf s v x b = shiftedBoostedComplementaryErf s v x' b' := by
  have horth : (x - b) - (x' - b') ∈ (spanSubspace s v)ᗮ := mem_orth_iff.mpr fun i hi ↦ by
    rw [inner_sub_right, inner_sub_right, inner_sub_right, hx i hi, hb i hi, sub_self]
  let b₀ := stdOrthonormalBasis ℝ V
  rw [shiftedBoostedComplementaryErf_eq_integral b₀, shiftedBoostedComplementaryErf_eq_integral b₀]
  congr 1; ext y; congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hd : ⟪biorthDualVec s v k, x - b⟫ = ⟪biorthDualVec s v k, x' - b'⟫ :=
    sub_eq_zero.mp (by rw [← inner_sub_right]; exact horth _ (biorthDualVec_mem_spanSubspace s v k))
  rw [inner_add_right, inner_add_right, hx k hk, hd]

/-- Left-block invariance of `biorthDualVec` under orthogonal disjoint union. -/
theorem biorthDualVec_union_orthogonal_left [DecidableEq ι] {s t : Finset ι} (hd : Disjoint s t)
    {v : ι → V} (horth : ∀ i ∈ s, ∀ j ∈ t, ⟪v i, v j⟫ = 0) {i : ι} (hi : i ∈ s) :
    biorthDualVec (s ∪ t) v i = biorthDualVec s v i := by
  have hit := Finset.disjoint_left.mp hd hi
  have he : (s ∪ t).erase i = s.erase i ∪ t := by
    ext k; simp only [Finset.mem_erase, Finset.mem_union, ne_eq]
    exact ⟨fun ⟨hn, h⟩ ↦ h.imp (fun hs ↦ ⟨hn, hs⟩) id,
      fun h ↦ h.elim (fun ⟨hn, hs⟩ ↦ ⟨hn, Or.inl hs⟩) fun ht ↦ ⟨fun hk ↦ hit (hk ▸ ht), Or.inr ht⟩⟩
  let U := spanSubspace (s.erase i) v; let Z := spanSubspace (s.erase i ∪ t) v
  have hUW : U ≤ (spanSubspace t v)ᗮ := span_le_iff.mpr fun k hk ↦ mem_orth_iff.mpr fun j hj ↦
    real_inner_comm (v k) (v j) ▸ horth k (Finset.erase_subset i s hk) j hj
  have hst : Z.starProjection (v i) = U.starProjection (v i) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (span_mono Finset.subset_union_left v (U.starProjection_apply_mem _))
      (mem_orth_iff.mpr fun k hk ↦ ?_)
    rcases Finset.mem_union.mp hk with hke | hkt
    · exact (U.sub_starProjection_mem_orthogonal (v i)) _ (mem_span hke)
    · rw [inner_sub_right, real_inner_comm (v i), horth i hi k hkt,
        hUW (U.starProjection_apply_mem _) _ (mem_span hkt), sub_zero]
  rw [biorthDualVec_def, biorthDualVec_def,
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_union_left t hi)).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hi).elim,
    show projPerp ((s ∪ t).erase i) v (v i) = projPerp (s.erase i) v (v i) by
      rw [he, projPerp, projPerp]; exact congr_arg (v i - ·) hst]

/-- Right-block invariance of `biorthDualVec` under orthogonal disjoint union. -/
theorem biorthDualVec_union_orthogonal_right [DecidableEq ι] {s t : Finset ι} (hd : Disjoint s t)
    {v : ι → V} (horth : ∀ i ∈ s, ∀ j ∈ t, ⟪v i, v j⟫ = 0) {j : ι} (hj : j ∈ t) :
    biorthDualVec (s ∪ t) v j = biorthDualVec t v j := by
  rw [Finset.union_comm]; exact biorthDualVec_union_orthogonal_left hd.symm
    (fun j' hj' i' hi' ↦ real_inner_comm (v i') (v j') ▸ horth i' hi' j' hj') hj

/-- Orthogonal block factorization for `shiftedBoostedComplementaryErf`. -/
theorem shiftedBoostedComplementaryErf_union_orthogonal [DecidableEq ι] {s t : Finset ι}
    (hd : Disjoint s t) {v : ι → V} (horth : ∀ i ∈ s, ∀ j ∈ t, ⟪v i, v j⟫ = 0) (x b : V) :
    shiftedBoostedComplementaryErf (s ∪ t) v x b =
      shiftedBoostedComplementaryErf s v x b * shiftedBoostedComplementaryErf t v x b := by
  rw [shiftedBoostedComplementaryErf_def, shiftedBoostedComplementaryErf_def,
    shiftedBoostedComplementaryErf_def, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun u _ ↦ (u ∩ s, u ∩ t)) (fun p _ ↦ p.1 ∪ p.2)
    (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
    (fun p hp ↦ Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp (Finset.mem_product.mp hp).1)
      (Finset.mem_powerset.mp (Finset.mem_product.mp hp).2)))
    (fun u hu ↦ by rw [← Finset.inter_union_distrib_left,
      Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hu)])
    (fun p hp ↦ by
      have h1 := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
      have h2 := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
      refine Prod.ext (by ext k; simp only [Finset.mem_inter, Finset.mem_union]; exact
        ⟨fun ⟨hku, hks⟩ ↦ hku.elim id fun hkt ↦ (Finset.disjoint_left.mp hd hks (h2 hkt)).elim,
          fun hk1 ↦ ⟨Or.inl hk1, h1 hk1⟩⟩)
        (by ext k; simp only [Finset.mem_inter, Finset.mem_union]; exact
          ⟨fun ⟨hku, hkt⟩ ↦ hku.elim (fun hk1 ↦ (Finset.disjoint_left.mp hd (h1 hk1) hkt).elim) id,
            fun hk2 ↦ ⟨Or.inr hk2, h2 hk2⟩⟩))
    (fun u hu ↦ ?_)
  set u₁ := u ∩ s; set u₂ := u ∩ t
  have hu₁ : u₁ ⊆ s := Finset.inter_subset_right; have hu₂ : u₂ ⊆ t := Finset.inter_subset_right
  have hd_u := hd.mono hu₁ hu₂
  have hu_eq : u = u₁ ∪ u₂ := by rw [← Finset.inter_union_distrib_left,
    Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hu)]
  have hcard : (s ∪ t).card - u.card = (s.card - u₁.card) + (t.card - u₂.card) := by
    rw [hu_eq, Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hd_u]
    have := Finset.card_le_card hu₁; have := Finset.card_le_card hu₂; omega
  have hsd : (s ∪ t) \ u = (s \ u₁) ∪ (t \ u₂) := by
    ext k; simp only [u₁, u₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
  have hp1 : (∏ i ∈ s \ u₁, realSign ⟪biorthDualVec (s ∪ t) v i, x - b⟫) =
      ∏ i ∈ s \ u₁, realSign ⟪biorthDualVec s v i, x - b⟫ := Finset.prod_congr rfl fun i hi ↦ by
    rw [biorthDualVec_union_orthogonal_left hd horth (Finset.sdiff_subset hi)]
  have hp2 : (∏ j ∈ t \ u₂, realSign ⟪biorthDualVec (s ∪ t) v j, x - b⟫) =
      ∏ j ∈ t \ u₂, realSign ⟪biorthDualVec t v j, x - b⟫ := Finset.prod_congr rfl fun j hj ↦ by
    rw [biorthDualVec_union_orthogonal_right hd horth (Finset.sdiff_subset hj)]
  rw [hcard, pow_add, show boostedErf u v x = boostedErf u₁ v x * boostedErf u₂ v x by
      rw [hu_eq]
      exact boostedErf_union_orthogonal hd_u (fun i hi j hj ↦ horth i (hu₁ hi) j (hu₂ hj)) x,
    hsd, Finset.prod_union (hd.mono Finset.sdiff_subset Finset.sdiff_subset), hp1, hp2]; ring

/-- Orthogonal block factorization for `boostedComplementaryErf`. -/
theorem boostedComplementaryErf_union_orthogonal [DecidableEq ι] {s t : Finset ι}
    (hd : Disjoint s t) {v : ι → V} (horth : ∀ i ∈ s, ∀ j ∈ t, ⟪v i, v j⟫ = 0) (x : V) :
    boostedComplementaryErf (s ∪ t) v x =
      boostedComplementaryErf s v x * boostedComplementaryErf t v x :=
  shiftedBoostedComplementaryErf_union_orthogonal hd horth x 0

end Symmetries

/-- Parity of `shiftedComplementaryErf`. -/
theorem shiftedComplementaryErf_neg (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u b : EuclideanSpace ℝ (Fin n)) :
    shiftedComplementaryErf n M (-u) (-b) = (-1 : ℝ) ^ n * shiftedComplementaryErf n M u b := by
  simpa [shiftedComplementaryErf] using
    shiftedBoostedComplementaryErf_neg Finset.univ (colVec M) u b

/-- Parity $M_n(\mathcal{M}; -u) = (-1)^n M_n(\mathcal{M}; u)$. -/
theorem complementaryErf_neg (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    complementaryErf n M (-u) = (-1 : ℝ) ^ n * complementaryErf n M u := by
  simpa [complementaryErf] using boostedComplementaryErf_neg Finset.univ (colVec M) u

/-- At the origin, `complementaryErf` agrees with `generalizedErf`. -/
theorem complementaryErf_apply_zero (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    complementaryErf n M 0 = generalizedErf n M 0 := by
  rw [complementaryErf_def, boostedComplementaryErf_apply_zero, boostedErf_univ_colVec]

/-! ### Cauchy--Pythagoras Gaussian tail bounds and large-argument ray limits -/

private lemma abs_prod_sub_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∏ k ∈ s, (realSign (f k) - realSign (g k))| ≤ (2 : ℝ) ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
      rw [Finset.prod_cons, Finset.card_cons, pow_succ', abs_mul]
      exact mul_le_mul (abs_realSign_sub_le_two _ _) ih (abs_nonneg _) (by positivity)

private lemma gauss_3pi4 (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(3 * Real.pi / 4) * ‖u‖ ^ 2)) ∧
      (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-(3 * Real.pi / 4) * ‖u‖ ^ 2)) ≤ (2 : ℝ) ^ d := by
  have h1d : Integrable (fun t : ℝ ↦ Real.exp (-(3 * Real.pi / 4) * t ^ 2)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (by positivity : 0 < 3 * Real.pi / 4)
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let g : (Fin d → ℝ) → ℝ := fun f ↦ ∏ i : Fin d, Real.exp (-(3 * Real.pi / 4) * (f i) ^ 2)
  have hcongr : (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(3 * Real.pi / 4) * ‖u‖ ^ 2)) =
      fun u ↦ g ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm u) := by
    ext u; have hnsq : ‖u‖ ^ 2 = ∑ i : Fin d, (u.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    change Real.exp _ = g u.ofLp; simp only [g, hnsq, Finset.mul_sum, ← Real.exp_sum]
  refine ⟨?_, ?_⟩
  · rw [hcongr]
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
      (Integrable.fintype_prod fun _ ↦ h1d)
  · rw [hcongr, hmp.integral_comp' g]; dsimp only [g]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_pow
      (fun t : ℝ ↦ Real.exp (-(3 * Real.pi / 4) * t ^ 2)), Fintype.card_fin,
      show (∫ t : ℝ, Real.exp (-(3 * Real.pi / 4) * t ^ 2)) = Real.sqrt (4 / 3) by
        rw [integral_gaussian (3 * Real.pi / 4)]; congr 1; field_simp [Real.pi_ne_zero]]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ d
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)

section TailAndRay
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma inner_nonpos_of_prod_ne {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun k : s ↦ v k.1)) {c z : V} (hc : c ∈ spanSubspace s v)
    (hp : (∏ k ∈ s, (realSign ⟪v k, z⟫ - realSign ⟪biorthDualVec s v k, c⟫)) ≠ 0) : ⟪c, z⟫ ≤ 0 := by
  rw [← Submodule.starProjection_eq_self_iff.mpr hc,
    starProjection_spanSubspace_eq_sum hli, sum_inner]
  refine Finset.sum_nonpos fun k hk ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, mul_comm]
  exact mul_nonpos_of_realSign_sub_ne_zero ((Finset.prod_ne_zero_iff.mp hp) k hk)

private lemma reduce_span {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun i : s ↦ v i.1)) (x b : V) :
    ∃ vW : ι → spanSubspace s v, Module.finrank ℝ (spanSubspace s v) = s.card ∧
      LinearIndependent ℝ (fun i : s ↦ vW i.1) ∧ spanSubspace s vW = ⊤ ∧
      shiftedBoostedComplementaryErf s v x b = shiftedBoostedComplementaryErf s vW
        ((spanSubspace s v).orthogonalProjectionOnto x)
        ((spanSubspace s v).orthogonalProjectionOnto b) := by
  classical
  let W := spanSubspace s v
  let vW : ι → W := fun i ↦ if hi : i ∈ s then ⟨v i, mem_span hi⟩ else 0
  have hli_W : LinearIndependent ℝ (fun i : s ↦ vW i.1) := LinearIndependent.of_comp W.subtype
    (by rwa [show (W.subtype ∘ fun i : s ↦ vW i.1) = fun i : s ↦ v i.1 by ext i; simp [vW]])
  have htop : spanSubspace s vW = ⊤ := by
    rw [eq_top_iff]; rintro ⟨w, hw⟩ _
    have hm : w ∈ (spanSubspace s vW).map W.subtype := by
      have hsub : ∀ i ∈ s, (W.subtype ∘ vW) i = v i := fun i hi ↦ by simp [vW, hi]
      rw [spanSubspace, Submodule.map_span, ← Set.image_comp, Set.image_congr hsub]; exact hw
    rcases hm with ⟨u, hu, huw⟩; exact (Subtype.ext huw : u = ⟨w, hw⟩) ▸ hu
  have hfr : Module.finrank ℝ W = s.card := by
    let B : Module.Basis s ℝ W := Module.Basis.mk hli_W (by
      rw [← htop, spanSubspace,
        show Set.range (fun i : s ↦ vW i.1) = vW '' (s : Set ι) by ext; simp])
    rw [Module.finrank_eq_card_basis B, Fintype.card_coe]
  have hpin : ∀ z : V, ∀ i ∈ s, ⟪v i, z⟫ = ⟪v i, W.starProjection z⟫ := fun z i hi ↦ by
    have h0 := W.starProjection_inner_eq_zero z (v i) (mem_span hi)
    rw [inner_sub_left, sub_eq_zero] at h0; rw [real_inner_comm, h0, real_inner_comm]
  refine ⟨vW, hfr, hli_W, htop, ?_⟩
  rw [shiftedBoostedComplementaryErf_eq_of_inner_eq (hpin x) (hpin b),
    ← shiftedBoostedComplementaryErf_congr_smul_pos (w := W.subtypeₗᵢ ∘ vW) (c := fun _ ↦ 1)
      (fun _ _ ↦ zero_lt_one) (fun i hi ↦ show (W.subtypeₗᵢ ∘ vW) i = 1 • v i by simp [vW, hi])]
  exact shiftedBoostedComplementaryErf_isometry W.subtypeₗᵢ s vW
    (W.orthogonalProjectionOnto x) (W.orthogonalProjectionOnto b)

/-- Cauchy--Pythagoras Gaussian tail bound for `boostedComplementaryErf`. -/
theorem abs_boostedComplementaryErf_le {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun i : s ↦ v i.1)) (x : V) :
    |boostedComplementaryErf s v x| ≤
      (2 : ℝ) ^ s.card * Real.exp (-Real.pi * ‖(spanSubspace s v).starProjection x‖ ^ 2) := by
  let W := spanSubspace s v; rcases reduce_span hli x 0 with ⟨vW, _, hli_W, htop, heq⟩
  rw [boostedComplementaryErf_def, heq, map_zero]
  let β := stdOrthonormalBasis ℝ W; let xW := W.orthogonalProjectionOnto x
  rw [shiftedBoostedComplementaryErf_eq_integral_sub β, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_exp_neg_pi_norm_sq.const_mul ((2 : ℝ) ^ s.card * Real.exp (-Real.pi * ‖xW‖ ^ 2)))
    (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq ?_)
  · dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), sub_zero]
    by_cases h0 :
        (∏ k ∈ s, (realSign ⟪vW k, β.repr.symm u⟫ - realSign ⟪biorthDualVec s vW k, xW⟫)) = 0
    · rw [h0, abs_zero, mul_zero]; positivity
    · have hle0 := inner_nonpos_of_prod_ne hli_W (by rw [htop]; trivial) h0
      have hnorm : ‖xW‖ ^ 2 + ‖u‖ ^ 2 ≤ ‖β.repr xW - u‖ ^ 2 := by
        rw [← β.repr.symm.norm_map (β.repr xW - u), map_sub,
          LinearIsometryEquiv.symm_apply_apply, norm_sub_sq_real, β.repr.symm.norm_map]; linarith
      have hexp : Real.exp (-Real.pi * ‖β.repr xW - u‖ ^ 2) ≤
          Real.exp (-Real.pi * ‖xW‖ ^ 2) * Real.exp (-Real.pi * ‖u‖ ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      exact (mul_le_mul hexp (abs_prod_sub_le _ _ _) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
  · rw [integral_const_mul, integral_exp_neg_pi_norm_sq, mul_one]; rfl

/-- Shifted Cauchy--Pythagoras Gaussian tail bound for `shiftedBoostedComplementaryErf`. -/
theorem abs_shiftedBoostedComplementaryErf_le {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun i : s ↦ v i.1)) (x b : V) :
    |shiftedBoostedComplementaryErf s v x b| ≤
      (2 : ℝ) ^ (2 * s.card) * Real.exp (3 * Real.pi * ‖(spanSubspace s v).starProjection b‖ ^ 2) *
        Real.exp (-(3 * Real.pi / 4) * ‖(spanSubspace s v).starProjection (x - b)‖ ^ 2) := by
  let W := spanSubspace s v; rcases reduce_span hli x b with ⟨vW, hfr, hli_W, htop, heq⟩; rw [heq]
  let β := stdOrthonormalBasis ℝ W
  let xW := W.orthogonalProjectionOnto x; let bW := W.orthogonalProjectionOnto b; let cW := xW - bW
  have hcn : ‖cW‖ = ‖W.starProjection (x - b)‖ := by
    rw [show cW = W.orthogonalProjectionOnto (x - b) from (map_sub _ x b).symm]; rfl
  have hbn : ‖bW‖ = ‖W.starProjection b‖ := rfl
  let C : ℝ := (2 : ℝ) ^ s.card * Real.exp (3 * Real.pi * ‖bW‖ ^ 2) *
    Real.exp (-(3 * Real.pi / 4) * ‖cW‖ ^ 2)
  have ⟨hint, hle_int⟩ := gauss_3pi4 (Module.finrank ℝ W)
  rw [shiftedBoostedComplementaryErf_eq_integral_sub β, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hint.const_mul C)
    (Filter.Eventually.of_forall fun u ↦ ?_)).trans ?_)
  · dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases h0 : (∏ k ∈ s, (realSign ⟪vW k, β.repr.symm u⟫ -
        realSign ⟪biorthDualVec s vW k, xW - bW⟫)) = 0
    · rw [h0, abs_zero, mul_zero]; positivity
    · set z := β.repr.symm u
      have hle0 := inner_nonpos_of_prod_ne hli_W (by rw [htop]; trivial) h0
      have hcz : ‖cW‖ ^ 2 + ‖u‖ ^ 2 ≤ ‖cW - z‖ ^ 2 := by
        have hs := norm_sub_sq_real cW z
        rw [show ‖z‖ = ‖u‖ from β.repr.symm.norm_map u] at hs; linarith
      have hsq : 3 / 4 * ‖cW - z‖ ^ 2 - 3 * ‖bW‖ ^ 2 ≤ ‖xW - z‖ ^ 2 := by
        let a := cW - z; have hnn : 0 ≤ ‖(1 / 2 : ℝ) • a + (2 : ℝ) • bW‖ ^ 2 := sq_nonneg _
        rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hnn
        have hab := norm_add_sq_real a bW
        rw [show xW - z = a + bW by dsimp only [a, cW]; abel]; linarith
      have hiso : ‖β.repr xW - u‖ = ‖xW - z‖ := by
        rw [← β.repr.symm.norm_map (β.repr xW - u), map_sub, LinearIsometryEquiv.symm_apply_apply]
      have hexp : Real.exp (-Real.pi * ‖β.repr xW - u‖ ^ 2) ≤ Real.exp (3 * Real.pi * ‖bW‖ ^ 2) *
          Real.exp (-(3 * Real.pi / 4) * ‖cW‖ ^ 2) * Real.exp (-(3 * Real.pi / 4) * ‖u‖ ^ 2) := by
        rw [hiso, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      exact (mul_le_mul hexp (abs_prod_sub_le _ _ _) (abs_nonneg _) (by positivity)).trans_eq
        (by simp only [C]; ring)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hle_int (by dsimp only [C]; positivity)).trans_eq ?_
    rw [hfr]; simp only [C, W, two_mul, pow_add, hbn, hcn]; ring

/-- Large-argument ray limit for `boostedComplementaryErf`. -/
theorem tendsto_boostedComplementaryErf_smul_atTop {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun i : s ↦ v i.1)) (x : V) :
    Tendsto (fun lam : ℝ ↦ boostedComplementaryErf s v (lam • x)) atTop
      (𝓝 (boostedErf s v 0 * kroneckerSpace ((spanSubspace s v).orthogonalProjectionOnto x))) := by
  let W := spanSubspace s v; by_cases hp : W.orthogonalProjectionOnto x = 0
  · rw [hp, kroneckerSpace_zero, mul_one]
    have hx0 := mem_orth_iff.mp (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hp)
    have hc : ∀ lam : ℝ, boostedComplementaryErf s v (lam • x) = boostedErf s v 0 := fun lam ↦ by
      rw [boostedComplementaryErf_def, shiftedBoostedComplementaryErf_eq_of_inner_eq (x' := 0)
        (b' := 0) (fun i hi ↦ by rw [inner_smul_right, hx0 i hi, mul_zero, inner_zero_right])
        (fun _ _ ↦ rfl), ← boostedComplementaryErf_def, boostedComplementaryErf_apply_zero]
    simp_rw [hc]; exact tendsto_const_nhds
  · rw [kroneckerSpace_of_ne hp, mul_zero]
    have hpos : 0 < Real.pi * ‖W.starProjection x‖ ^ 2 :=
      mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr fun h0 ↦ hp (Subtype.ext h0)) 2)
    have hexp : Tendsto (fun lam : ℝ ↦
        (2 : ℝ) ^ s.card * Real.exp (-(Real.pi * ‖W.starProjection x‖ ^ 2) * lam ^ 2))
        atTop (𝓝 0) := by
      have h := Tendsto.const_mul ((2 : ℝ) ^ s.card) (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))
      rwa [mul_zero] at h
    refine squeeze_zero_norm (fun lam ↦ ?_) hexp
    rw [Real.norm_eq_abs]; refine (abs_boostedComplementaryErf_le hli (lam • x)).trans_eq ?_
    change (2 : ℝ) ^ s.card * Real.exp (-Real.pi * ‖W.starProjection (lam • x)‖ ^ 2) = _
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring_nf

end TailAndRay

/-- Cauchy--Pythagoras Gaussian tail bound for `complementaryErf`
when $\det \mathcal{M} \ne 0$. -/
theorem abs_complementaryErf_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (u : EuclideanSpace ℝ (Fin n)) :
    |complementaryErf n M u| ≤ (2 : ℝ) ^ n * Real.exp (-Real.pi * ‖u‖ ^ 2) := by
  have h := abs_boostedComplementaryErf_le (li_colVec hM) u
  rwa [Finset.card_fin, span_univ_colVec hM, Submodule.starProjection_top,
    ContinuousLinearMap.id_apply] at h

/-- Shifted Gaussian tail bound for `shiftedComplementaryErf` when $\det \mathcal{M} \ne 0$. -/
theorem abs_shiftedComplementaryErf_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (u b : EuclideanSpace ℝ (Fin n)) :
    |shiftedComplementaryErf n M u b| ≤
      (2 : ℝ) ^ (2 * n) * Real.exp (3 * Real.pi * ‖b‖ ^ 2) *
        Real.exp (-(3 * Real.pi / 4) * ‖u - b‖ ^ 2) := by
  have h := abs_shiftedBoostedComplementaryErf_le (li_colVec hM) u b
  rwa [Finset.card_fin, span_univ_colVec hM, Submodule.starProjection_top,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at h

/-- Large-argument ray limit for `complementaryErf` when $\det \mathcal{M} \ne 0$. -/
theorem tendsto_complementaryErf_smul_atTop {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (u : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun lam : ℝ ↦ complementaryErf n M (lam • u)) atTop
      (𝓝 (generalizedErf n M 0 * kroneckerSpace u)) := by
  have h := tendsto_boostedComplementaryErf_smul_atTop (li_colVec hM) u
  have hk : kroneckerSpace ((spanSubspace Finset.univ (colVec M)).orthogonalProjectionOnto u) =
      kroneckerSpace u := by
    by_cases hu : u = 0
    · subst hu; simp
    · refine (kroneckerSpace_of_ne fun h0 ↦ hu ?_).trans (kroneckerSpace_of_ne hu).symm
      have hm := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp h0
      rwa [span_univ_colVec hM, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hm
  rwa [boostedErf_univ_colVec, hk] at h

/-! ### Nazaroglu sign identity via simplicial-cone projection and forward expansion -/

private def sgnBool (b : Bool) : ℝ := if b then 1 else -1

private lemma sgnBool_mul_self (b : Bool) : sgnBool b * sgnBool b = 1 := by
  cases b <;> simp [sgnBool]

private lemma sgnBool_ne_zero (b : Bool) : sgnBool b ≠ 0 := by cases b <;> simp [sgnBool]

section Nazaroglu
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def coneFace (s t : Finset ι) (v : ι → V) (y : V) (σ : s → Bool) : Prop :=
  (∀ k : s, k.1 ∈ t → 0 < sgnBool (σ k) * ⟪biorthDualVec t v k.1, y⟫) ∧
    (∀ k : s, k.1 ∉ t → sgnBool (σ k) * ⟪projPerp t v (v k.1), y⟫ ≤ 0)

private lemma existsUnique_coneFace {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun i : s ↦ v i.1)) (y : V) (σ : s → Bool) :
    ∃! t : Finset ι, t ∈ s.powerset ∧ coneFace s t v y σ := by
  classical
  let w : s → V := fun k ↦ sgnBool (σ k) • v k.1
  let Φ : (s → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c ↦ ∑ k : s, c k • w k
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    have h0 := Fintype.linearIndependent_iff.mp hli (fun k ↦ c k * sgnBool (σ k))
      (by simpa [Φ, w, mul_smul] using hc)
    ext k; exact (mul_eq_zero.mp (h0 k)).resolve_right (sgnBool_ne_zero (σ k))
  let K : Set (s → ℝ) := Set.pi Set.univ fun _ : s ↦ Set.Ici (0 : ℝ); let C : Set V := Φ '' K
  have hC_conv : Convex ℝ C := (convex_pi fun _ _ ↦ convex_Ici 0).linear_image Φ
  have hC_comp : IsComplete C := by
    obtain ⟨L, -, hL⟩ := Φ.injective_iff_antilipschitz.mp hΦ_inj
    have hK : IsClosed K := (show K = ⋂ k : s, (fun c : s → ℝ ↦ c k) ⁻¹' Set.Ici 0 by
      ext c; simp only [K, Set.mem_pi, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
      exact ⟨fun h k ↦ h k trivial, fun h k _ ↦ h k⟩) ▸
        isClosed_iInter fun k ↦ isClosed_Ici.preimage (continuous_apply k)
    exact ((hL.isClosedEmbedding
      Φ.toContinuousLinearMap.uniformContinuous).isClosedMap K hK).isComplete
  have hC_ne : C.Nonempty := ⟨0, ⟨0, fun _ _ ↦ le_rfl, map_zero Φ⟩⟩
  obtain ⟨_, ⟨c, hcK, rfl⟩, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp hC_conv y
  have hp_var : ∀ q ∈ C, ⟪y - Φ c, q - Φ c⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_conv ⟨c, hcK, rfl⟩).mp hmin
  have huniq : ∀ {p₁ p₂ : V}, p₁ ∈ C → p₂ ∈ C → (∀ q ∈ C, ⟪y - p₁, q - p₁⟫ ≤ 0) →
      (∀ q ∈ C, ⟪y - p₂, q - p₂⟫ ≤ 0) → p₁ = p₂ := fun {p₁ p₂} hp₁ hp₂ h1 h2 ↦ by
    have hc : ‖p₂ - p₁‖ ^ 2 = ⟪y - p₁, p₂ - p₁⟫ + ⟪y - p₂, p₁ - p₂⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left, inner_sub_left,
        inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right]; ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [h1 p₂ hp₂, h2 p₁ hp₁]) (sq_nonneg _))))).symm
  let coeffOf : Finset ι → s → ℝ := fun t k ↦
    if k.1 ∈ t then sgnBool (σ k) * ⟪biorthDualVec t v k.1, y⟫ else 0
  have hΦ_cf : ∀ {t : Finset ι}, t ⊆ s → Φ (coeffOf t) = (spanSubspace t v).starProjection y := by
    intro t hts; rw [show Φ (coeffOf t) = ∑ k : s, coeffOf t k • w k from rfl,
      starProjection_spanSubspace_eq_sum (li_sub hts hli) y]
    have hs1 : (∑ k : s, coeffOf t k • w k) =
        ∑ i ∈ s, if i ∈ t then ⟪biorthDualVec t v i, y⟫ • v i else 0 := by
      rw [← Finset.sum_attach s]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [coeffOf, w]; split_ifs
      · rw [smul_smul, mul_right_comm, sgnBool_mul_self, one_mul]
      · simp
    rw [hs1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hts]
  have hvar_pred : ∀ {t : Finset ι}, t ∈ s.powerset → coneFace s t v y σ →
      coeffOf t ∈ K ∧ ∀ q ∈ C, ⟪y - Φ (coeffOf t), q - Φ (coeffOf t)⟫ ≤ 0 := fun {t} ht hpred ↦ by
    refine ⟨fun k _ ↦ by
      dsimp only [coeffOf]; split_ifs with h; exacts [(hpred.1 k h).le, le_rfl], ?_⟩
    rintro _ ⟨d, hd, rfl⟩; rw [hΦ_cf (Finset.mem_powerset.mp ht)]
    have h0 : ⟪projPerp t v y, (spanSubspace t v).starProjection y⟫ = 0 :=
      (spanSubspace t v).starProjection_inner_eq_zero y _ (Submodule.starProjection_apply_mem _ _)
    change ⟪projPerp t v y, Φ d - (spanSubspace t v).starProjection y⟫ ≤ 0
    rw [inner_sub_right, h0, sub_zero, show Φ d = ∑ k : s, d k • w k from rfl, inner_sum]
    refine Finset.sum_nonpos fun k _ ↦ ?_; dsimp only [w]; rw [inner_smul_right, inner_smul_right]
    by_cases hkt : k.1 ∈ t
    · rw [real_inner_comm, inner_v_projPerp hkt, mul_zero, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (hd k trivial)
        (by rw [inner_projPerp_eq, real_inner_comm (projPerp t v (v k.1)) y]; exact hpred.2 k hkt)
  let t₀ := (s.attach.filter fun k ↦ 0 < c k).map ⟨Subtype.val, Subtype.val_injective⟩
  have ht₀_m : ∀ k : s, k.1 ∈ t₀ ↔ 0 < c k := fun k ↦ by simp [t₀]
  have ht₀_s : t₀ ⊆ s := fun i hi ↦ by rcases Finset.mem_map.mp hi with ⟨k, _, rfl⟩; exact k.2
  have hwk_le : ∀ k : s, ⟪y - Φ c, w k⟫ ≤ 0 := fun k ↦ by
    let d : s → ℝ := fun j ↦ c j + if j = k then 1 else 0
    have h := hp_var (Φ d)
      ⟨d, fun j _ ↦ add_nonneg (hcK j trivial) (by split_ifs <;> norm_num), rfl⟩
    rwa [show Φ d - Φ c = w k by simp [Φ, d, add_smul, Finset.sum_add_distrib]] at h
  have hp_orth : ⟪y - Φ c, Φ c⟫ = 0 := by
    have h0 := hp_var 0 ⟨0, fun _ _ ↦ le_rfl, map_zero Φ⟩
    have h2 := hp_var (Φ ((2 : ℝ) • c))
      ⟨(2 : ℝ) • c, fun k _ ↦ mul_nonneg zero_le_two (hcK k trivial), rfl⟩
    rw [zero_sub, inner_neg_right, neg_nonpos] at h0
    exact le_antisymm (by simpa [map_smul, two_smul] using h2) h0
  have hwk0 : ∀ k : s, 0 < c k → ⟪y - Φ c, v k.1⟫ = 0 := fun k hck ↦ by
    have hs0 : ∑ j : s, c j * ⟪y - Φ c, w j⟫ = 0 := by
      simpa [Φ, inner_sum, inner_smul_right] using hp_orth
    have hj0 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hcK j trivial) (hwk_le j)).mp hs0 k (Finset.mem_univ k)
    have hwk0 := (mul_eq_zero.mp hj0).resolve_left hck.ne'; rw [inner_smul_right] at hwk0
    exact (mul_eq_zero.mp hwk0).resolve_left (sgnBool_ne_zero (σ k))
  have hΦc_mem : Φ c ∈ spanSubspace t₀ v := by
    rw [show Φ c = ∑ k : s, c k • w k from rfl]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    rcases lt_or_eq_of_le (hcK k trivial) with hp | hz
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_span ((ht₀_m k).mpr hp)))
    · rw [← hz, zero_smul]; exact Submodule.zero_mem _
  have hΦc_star : (spanSubspace t₀ v).starProjection y = Φ c :=
    Submodule.eq_starProjection_of_mem_orthogonal hΦc_mem (mem_orth_iff.mpr fun i hi ↦ by
      rw [real_inner_comm]; exact hwk0 ⟨i, ht₀_s hi⟩ ((ht₀_m _).mp hi))
  have hc_eq : c = coeffOf t₀ := hΦ_inj ((hΦ_cf ht₀_s).trans hΦc_star).symm
  refine ⟨t₀, ⟨Finset.mem_powerset.mpr ht₀_s, fun k hkt ↦ ?_, fun k _ ↦ ?_⟩, fun t ⟨ht, hpred⟩ ↦ ?_⟩
  · have hp := (ht₀_m k).mp hkt
    rwa [hc_eq, show coeffOf t₀ k = sgnBool (σ k) * ⟪biorthDualVec t₀ v k.1, y⟫ by
      simp [coeffOf, hkt]] at hp
  · have hle := hwk_le k; rwa [show y - Φ c = projPerp t₀ v y by simp [projPerp, hΦc_star],
      inner_smul_right, inner_projPerp_eq, real_inner_comm (projPerp t₀ v (v k.1)) y] at hle
  · obtain ⟨hc₁, hvar₁⟩ := hvar_pred ht hpred
    have hce := hΦ_inj (huniq ⟨coeffOf t, hc₁, rfl⟩ ⟨c, hcK, rfl⟩ hvar₁ hp_var)
    ext i; refine ⟨fun hit ↦ ?_, fun hit₀ ↦ ?_⟩
    · let k : s := ⟨i, Finset.mem_powerset.mp ht hit⟩
      have hpos : 0 < coeffOf t k := by
        dsimp only [coeffOf]; rw [ite_eq_left_iff.mpr fun h ↦ (h hit).elim]; exact hpred.1 k hit
      rw [hce] at hpos; exact (ht₀_m k).mpr hpos
    · have hpos : 0 < coeffOf t ⟨i, ht₀_s hit₀⟩ := by rw [hce]; exact (ht₀_m _).mp hit₀
      by_contra hnot; dsimp only [coeffOf] at hpos
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at hpos; exact lt_irrefl 0 hpos

private lemma nazaroglu_empty [DecidableEq ι] (s : Finset ι) (v : ι → V)
    (hli : LinearIndependent ℝ (fun i : s ↦ v i.1)) (hs : s.Nonempty) (y : V) :
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * (∏ i ∈ t, realSign ⟪biorthDualVec t v i, y⟫) *
      ∏ j ∈ s \ t, realSign ⟪projPerp t v (v j), y⟫) = 0 := by
  classical
  let ff : Finset ι → s → Bool → ℝ := fun t k b ↦
    if k.1 ∈ t then if 0 < sgnBool b * ⟪biorthDualVec t v k.1, y⟫ then sgnBool b else 0
    else if sgnBool b * ⟪projPerp t v (v k.1), y⟫ ≤ 0 then sgnBool b else 0
  have hpe : ∀ t (σ : s → Bool), (if coneFace s t v y σ then ∏ k : s, sgnBool (σ k) else 0) =
      ∏ k : s, ff t k (σ k) := fun t σ ↦ by
    split_ifs with hp
    · refine Finset.prod_congr rfl fun k _ ↦ ?_; dsimp only [ff]; split_ifs with hkt h1 h2
      · rfl
      · exact (h1 (hp.1 k hkt)).elim
      · rfl
      · exact (h2 (hp.2 k hkt)).elim
    · symm; rw [Finset.prod_eq_zero_iff]; dsimp only [coneFace] at hp; push Not at hp
      by_cases h1 : ∀ k : s, k.1 ∈ t → 0 < sgnBool (σ k) * ⟪biorthDualVec t v k.1, y⟫
      · rcases hp h1 with ⟨k, hkt, hgt⟩
        exact ⟨k, Finset.mem_univ k, by simp [ff, hkt, not_le_of_gt hgt]⟩
      · push Not at h1; rcases h1 with ⟨k, hkt, hle⟩
        exact ⟨k, Finset.mem_univ k, by simp [ff, hkt, not_lt_of_ge hle]⟩
  have hsp : ∀ a : ℝ,
      (∑ b : Bool, if 0 < sgnBool b * a then sgnBool b else 0) = realSign a := fun a ↦ by
    simp only [Fintype.sum_bool, sgnBool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
      realSign_def]
    split_ifs <;> linarith
  have hsl : ∀ a : ℝ,
      (∑ b : Bool, if sgnBool b * a ≤ 0 then sgnBool b else 0) = -realSign a := fun a ↦ by
    simp only [Fintype.sum_bool, sgnBool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
      realSign_def]
    split_ifs <;> linarith
  have hint : ∀ t ∈ s.powerset,
      (∑ σ : s → Bool, if coneFace s t v y σ then ∏ k : s, sgnBool (σ k) else 0) =
        (-1 : ℝ) ^ (s.card - t.card) * (∏ i ∈ t, realSign ⟪biorthDualVec t v i, y⟫) *
          ∏ j ∈ s \ t, realSign ⟪projPerp t v (v j), y⟫ := fun t ht ↦ by
    have hts := Finset.mem_powerset.mp ht; simp_rw [hpe t]; rw [← Fintype.prod_sum]
    have hf : ∀ k : s, (∑ b : Bool, ff t k b) = if k.1 ∈ t then realSign ⟪biorthDualVec t v k.1, y⟫
        else -realSign ⟪projPerp t v (v k.1), y⟫ := fun k ↦ by
      dsimp only [ff]; split_ifs <;> [exact hsp _; exact hsl _]
    simp_rw [hf]
    have hatt := Finset.prod_attach s (fun i ↦ if i ∈ t then realSign ⟪biorthDualVec t v i, y⟫
      else -realSign ⟪projPerp t v (v i), y⟫)
    change (∏ k ∈ s.attach, (if k.1 ∈ t then realSign ⟪biorthDualVec t v k.1, y⟫
      else -realSign ⟪projPerp t v (v k.1), y⟫)) = _
    rw [hatt, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hts,
      show s.filter (fun x ↦ x ∉ t) = s \ t by ext; simp, Finset.prod_neg,
      Finset.card_sdiff_of_subset hts]; ring
  rw [← Finset.sum_congr rfl hint, Finset.sum_comm]
  have hu : ∀ σ : s → Bool,
      (∑ t ∈ s.powerset, if coneFace s t v y σ then ∏ k : s, sgnBool (σ k) else 0) =
        ∏ k : s, sgnBool (σ k) := fun σ ↦ by
    obtain ⟨t₀, ⟨ht₀, hp₀⟩, huniq⟩ := existsUnique_coneFace hli y σ
    rw [Finset.sum_eq_single t₀]
    exacts [ite_eq_left_iff.mpr fun h ↦ (h hp₀).elim,
      fun t ht hne ↦ ite_eq_right_iff.mpr fun hp ↦ (hne (huniq t ⟨ht, hp⟩)).elim,
      fun hnot ↦ (hnot ht₀).elim]
  simp_rw [hu]; rw [← Fintype.prod_sum]; rcases hs with ⟨i₀, hi₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀⟩ : s))
    (by rw [Fintype.sum_bool]; simp [sgnBool])

private lemma li_projPerp_sdiff [DecidableEq ι] {s l : Finset ι} (hls : l ⊆ s) {v : ι → V}
    (hli : LinearIndependent ℝ (fun i : s ↦ v i.1)) :
    LinearIndependent ℝ (fun i : (s \ l : Finset ι) ↦ projPerp l v (v i.1)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let c' : ι → ℝ := fun k ↦ if hk : k ∈ s \ l then c ⟨k, hk⟩ else 0
  have hmem : (∑ k ∈ s \ l, c' k • v k) ∈ spanSubspace l v := by
    have heq : (∑ k ∈ s \ l, c' k • projPerp l v (v k)) = 0 := by
      rw [← Finset.sum_attach (s \ l) (fun k ↦ c' k • projPerp l v (v k))]
      exact (Finset.sum_congr rfl fun k _ ↦ by simp only [c', k.2, dite_true]).trans hc
    have hp : (∑ k ∈ s \ l, c' k • v k) -
        (spanSubspace l v).starProjection (∑ k ∈ s \ l, c' k • v k) = 0 := by
      simpa [projPerp, map_sum, map_smul, Finset.sum_sub_distrib, smul_sub] using heq
    rw [sub_eq_zero.mp hp]; exact Submodule.starProjection_apply_mem _ _
  rw [spanSubspace, show v '' (l : Set ι) = Set.range fun j : l ↦ v j.1 by ext; simp] at hmem
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem with ⟨d, hd⟩
  let f : ι → ℝ := fun k ↦ if hkl : k ∈ l then -d ⟨k, hkl⟩ else c' k
  have hfs : ∑ k ∈ s, f k • v k = 0 := by
    have h1 : (∑ k ∈ s \ l, f k • v k) = ∑ k ∈ s \ l, c' k • v k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [f, (Finset.mem_sdiff.mp hk).2]
    have h2 : (∑ k ∈ l, f k • v k) = -(∑ j : l, d j • v j.1) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_attach l]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [f, j.2, neg_smul]
    rw [← Finset.sum_sdiff hls, h1, h2, hd, add_neg_cancel]
  have hf0 := Fintype.linearIndependent_iff.mp hli (fun k ↦ f k.1)
    (by
      have hs := Finset.sum_attach s (fun x ↦ f x • v x)
      change ∑ k ∈ s.attach, f k.1 • v k.1 = 0; rwa [hs])
  intro i; have hi := hf0 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩; dsimp only at hi
  simp only [f, c', (Finset.mem_sdiff.mp i.2).2, i.2, dite_false, dite_true] at hi; exact hi

/-- **Nazaroglu Sign Identity** across all walls. -/
theorem nazaroglu_sign_identity [DecidableEq ι] {s l : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun i : s ↦ v i.1)) (hls : l ⊂ s) (y : V) :
    (∑ t ∈ s.powerset.filter (l ⊆ ·), (-1 : ℝ) ^ (t.card - l.card) *
      (∏ i ∈ t \ l, realSign ⟪biorthDualVec t v i, y⟫) *
      ∏ j ∈ s \ t, realSign ⟪projPerp t v (v j), y⟫) = 0 := by
  let s' := s \ l; let v' : ι → V := fun k ↦ projPerp l v (v k)
  have hne : s'.Nonempty := by
    rcases Finset.exists_of_ssubset hls with ⟨j, h1, h2⟩; exact ⟨j, Finset.mem_sdiff.mpr ⟨h1, h2⟩⟩
  have hli' : LinearIndependent ℝ (fun i : s' ↦ v' i.1) := li_projPerp_sdiff hls.subset hli
  have he0 : (∑ u ∈ s'.powerset, (-1 : ℝ) ^ u.card * (∏ i ∈ u, realSign ⟪biorthDualVec u v' i, y⟫) *
      ∏ j ∈ s' \ u, realSign ⟪projPerp u v' (v' j), y⟫) = 0 := by
    have hm := congr_arg ((-1 : ℝ) ^ s'.card * ·) (nazaroglu_empty s' v' hli' hne y)
    rw [mul_zero, Finset.mul_sum] at hm; rw [← hm]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hu)
    have hp : (-1 : ℝ) ^ s'.card * (-1 : ℝ) ^ (s'.card - u.card) = (-1 : ℝ) ^ u.card := by
      nth_rw 1 [show s'.card = (s'.card - u.card) + u.card from (Nat.sub_add_cancel hc).symm]
      rw [pow_add, mul_right_comm, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq,
        one_pow, one_mul]
    rw [← mul_assoc, ← mul_assoc, ← hp]
  rw [← he0]; refine Finset.sum_bij' (fun t _ ↦ t \ l) (fun u _ ↦ l ∪ u)
    (fun t ht ↦ Finset.mem_powerset.mpr fun k hk ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 (Finset.sdiff_subset hk),
        (Finset.mem_sdiff.mp hk).2⟩)
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hls.subset
      ((Finset.mem_powerset.mp hu).trans Finset.sdiff_subset)), Finset.subset_union_left⟩)
    (fun t ht ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp ht).2)
    (fun u hu ↦ by
      have hd := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hu)
      ext k; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨a, b⟩ ↦ a.resolve_left b, fun h ↦ ⟨Or.inr h, Finset.disjoint_right.mp hd h⟩⟩)
    (fun t ht ↦ ?_)
  rcases Finset.mem_filter.mp ht with ⟨hp, hlt⟩; have hts := Finset.mem_powerset.mp hp
  have hsd : s \ t = s' \ (t \ l) := by
    ext k; simp only [s', Finset.mem_sdiff]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨a, fun h ↦ b (hlt h)⟩, fun ⟨c, _⟩ ↦ b c⟩,
      fun ⟨⟨a, b⟩, c⟩ ↦ ⟨a, fun h ↦ c ⟨h, b⟩⟩⟩
  have hde : ∀ i ∈ t \ l, biorthDualVec t v i = biorthDualVec (t \ l) v' i := fun i hi ↦ by
    have hit := (Finset.mem_sdiff.mp hi).1; have hil := (Finset.mem_sdiff.mp hi).2
    have hfix : projPerp l v (biorthDualVec t v i) = biorthDualVec t v i := by
      rw [projPerp_orth]; exact Submodule.starProjection_eq_self_iff.mpr (mem_orth_iff.mpr
        fun j hj ↦ real_inner_comm (v j) _ ▸
          inner_biorthDualVec_of_ne (hlt hj) fun h ↦ hil (h ▸ hj))
    have hmtl : biorthDualVec t v i ∈ spanSubspace (t \ l) v' := by
      rw [← hfix]; refine Submodule.span_induction ?_
        (by rw [projPerp_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ by rw [projPerp_add]; exact Submodule.add_mem _ ha hb)
        (fun _ _ _ ha ↦ by rw [projPerp_smul]; exact Submodule.smul_mem _ _ ha)
        (biorthDualVec_mem_spanSubspace t v i)
      rintro _ ⟨k, hkt, rfl⟩; by_cases hkl : k ∈ l
      · rw [projPerp_def, Submodule.starProjection_eq_self_iff.mpr (mem_span hkl), sub_self]
        exact Submodule.zero_mem _
      · exact mem_span (Finset.mem_sdiff.mpr ⟨hkt, hkl⟩)
    have hsub' : t \ l ⊆ s' := fun k hk ↦ Finset.mem_sdiff.mpr
      ⟨hts (Finset.sdiff_subset hk), (Finset.mem_sdiff.mp hk).2⟩
    refine eq_biorthDualVec_of_mem_inner (li_sub hsub' hli') hi hmtl fun k hk ↦ ?_
    change ⟪biorthDualVec t v i, projPerp l v (v k)⟫ = _
    rw [← inner_projPerp_eq, hfix,
      inner_biorthDualVec_eq_ite (li_sub hts hli) hit (Finset.sdiff_subset hk)]
  have hpe : ∀ j, projPerp t v (v j) = projPerp (t \ l) v' (v' j) := fun j ↦ by
    dsimp only [v']; rw [projPerp_projPerp, Finset.union_sdiff_of_subset hlt]
  rw [(Finset.card_sdiff_of_subset hlt).symm, Finset.prod_congr rfl fun i hi ↦ by rw [hde i hi],
    Finset.prod_congr hsd fun j _ ↦ by rw [hpe j]]

/-- Forward expansion of `boostedErf` in terms of `shiftedBoostedComplementaryErf`. -/
theorem boostedErf_eq_sum_shiftedBoostedComplementaryErf [DecidableEq ι] {s : Finset ι}
    {v : ι → V} (hli : LinearIndependent ℝ (fun i : s ↦ v i.1)) (x b : V) :
    boostedErf s v x = ∑ t ∈ s.powerset, shiftedBoostedComplementaryErf t v x b *
      ∏ j ∈ s \ t, realSign ⟪projPerp t v (v j), x - b⟫ := by
  symm
  have hexp : ∀ t ∈ s.powerset, shiftedBoostedComplementaryErf t v x b *
      (∏ j ∈ s \ t, realSign ⟪projPerp t v (v j), x - b⟫) =
      ∑ l ∈ s.powerset, if l ⊆ t then boostedErf l v x *
        ((-1 : ℝ) ^ (t.card - l.card) * (∏ i ∈ t \ l, realSign ⟪biorthDualVec t v i, x - b⟫) *
          ∏ j ∈ s \ t, realSign ⟪projPerp t v (v j), x - b⟫) else 0 := fun t ht ↦ by
    have hpow : t.powerset = s.powerset.filter (· ⊆ t) := by
      ext l; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp ht), h⟩, And.right⟩
    rw [shiftedBoostedComplementaryErf_def, Finset.sum_mul, hpow, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hinner : ∀ l ∈ s.powerset, (∑ t ∈ s.powerset, if l ⊆ t then boostedErf l v x *
      ((-1 : ℝ) ^ (t.card - l.card) * (∏ i ∈ t \ l, realSign ⟪biorthDualVec t v i, x - b⟫) *
        ∏ j ∈ s \ t, realSign ⟪projPerp t v (v j), x - b⟫) else 0) =
      boostedErf l v x * ∑ t ∈ s.powerset.filter (l ⊆ ·), (-1 : ℝ) ^ (t.card - l.card) *
        (∏ i ∈ t \ l, realSign ⟪biorthDualVec t v i, x - b⟫) *
        ∏ j ∈ s \ t, realSign ⟪projPerp t v (v j), x - b⟫ :=
    fun _ _ ↦ by rw [← Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single s]
  · rw [show s.powerset.filter (s ⊆ ·) = {s} by
        ext t; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨a, b⟩ ↦ Finset.Subset.antisymm a b, fun h ↦ h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩,
      Finset.sum_singleton]; simp
  · exact fun l hl hls ↦ by
      rw [nazaroglu_sign_identity hli
        (ssubset_of_subset_of_ne (Finset.mem_powerset.mp hl) hls) (x - b), mul_zero]
  · exact fun hs ↦ (hs (Finset.mem_powerset.mpr Subset.rfl)).elim

/-- Unshifted forward expansion of `boostedErf` in terms of `boostedComplementaryErf`. -/
theorem boostedErf_eq_sum_boostedComplementaryErf [DecidableEq ι] {s : Finset ι} {v : ι → V}
    (hli : LinearIndependent ℝ (fun i : s ↦ v i.1)) (x : V) :
    boostedErf s v x = ∑ t ∈ s.powerset, boostedComplementaryErf t v x *
      ∏ j ∈ s \ t, realSign ⟪projPerp t v (v j), x⟫ := by
  simpa [boostedComplementaryErf] using boostedErf_eq_sum_shiftedBoostedComplementaryErf hli x 0

end Nazaroglu

/-- Forward expansion of $E_n(\mathcal{M}; u)$ with shift $b$ when $\det \mathcal{M} \ne 0$. -/
theorem generalizedErf_eq_sum_shiftedComplementaryErf {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (u b : EuclideanSpace ℝ (Fin n)) :
    generalizedErf n M u = ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
      shiftedBoostedComplementaryErf t (colVec M) u b *
        ∏ j ∈ Finset.univ \ t, realSign ⟪projPerp t (colVec M) (colVec M j), u - b⟫ := by
  rw [← boostedErf_univ_colVec]
  exact boostedErf_eq_sum_shiftedBoostedComplementaryErf (li_colVec hM) u b

/-- Unshifted forward expansion of $E_n(\mathcal{M}; u)$ when $\det \mathcal{M} \ne 0$. -/
theorem generalizedErf_eq_sum_complementaryErf {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (u : EuclideanSpace ℝ (Fin n)) :
    generalizedErf n M u = ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
      boostedComplementaryErf t (colVec M) u *
        ∏ j ∈ Finset.univ \ t, realSign ⟪projPerp t (colVec M) (colVec M j), u⟫ := by
  simpa [boostedComplementaryErf] using generalizedErf_eq_sum_shiftedComplementaryErf hM u 0

/-! ### Non-vacuity and sharpness witnesses -/

/-- Concrete rank-$1$ evaluation $M_1(I_1; -e_0) = \mathrm{erfc}(\sqrt{\pi})$. -/
theorem complementaryErf_one_id_neg_one :
    complementaryErf 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 fun _ ↦ (-1 : ℝ)) =
      TauCeti.Real.erfc (Real.sqrt Real.pi) := by
  rw [complementaryErf_one_of_pos (by simp : (0 : ℝ) < (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)]
  simp [realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]

/-- Strict positivity $M_1(I_1; -e_0) > 0$. -/
theorem complementaryErf_one_id_neg_one_pos :
    0 < complementaryErf 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 fun _ ↦ (-1 : ℝ)) := by
  rw [complementaryErf_one_id_neg_one]; exact TauCeti.Real.erfc_pos _

/-- Sharpness of `LinearIndependent` in `boostedErf_eq_sum_boostedComplementaryErf` on
collinear $(1, 1)$. -/
theorem not_boostedErf_eq_sum_collinear :
    boostedErf (Finset.univ : Finset (Fin 2)) (fun _ : Fin 2 ↦ (1 : ℝ)) (1 : ℝ) ≠
      ∑ t ∈ (Finset.univ : Finset (Fin 2)).powerset,
        boostedComplementaryErf t (fun _ : Fin 2 ↦ (1 : ℝ)) (1 : ℝ) *
          ∏ j ∈ Finset.univ \ t, realSign
            ⟪projPerp t (fun _ : Fin 2 ↦ (1 : ℝ)) ((fun _ : Fin 2 ↦ (1 : ℝ)) j), (1 : ℝ)⟫ := by
  let s : Finset (Fin 2) := Finset.univ; let v : Fin 2 → ℝ := fun _ ↦ 1; intro hEq
  have hlhs : boostedErf s v 1 = 1 := by
    let b : OrthonormalBasis (Fin 1) ℝ ℝ := OrthonormalBasis.mk (v := fun _ ↦ (1 : ℝ))
      (by rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j; simp)
      (by intro x _; rw [Submodule.mem_span_range_iff_exists_fun]; exact ⟨fun _ ↦ x, by simp⟩)
    rw [boostedErf_eq_integral_orthonormalBasis b]
    have hae : (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-Real.pi * ‖y‖ ^ 2) *
        ∏ i : Fin 2, realSign ⟪(1 : ℝ), (1 : ℝ) + b.repr.symm y⟫) =ᵐ[volume]
        fun y ↦ Real.exp (-Real.pi * ‖y‖ ^ 2) := by
      let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun y hy ↦ ?_)
        (by simp : volume ({y₀} : Set (EuclideanSpace ℝ (Fin 1))) = 0)
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hy ⊢; by_contra hne; apply hy
      have hy1 : 1 + y.ofLp 0 ≠ 0 :=
        fun h0 ↦ hne (PiLp.ext fun i ↦ by fin_cases i; change y.ofLp 0 = -1; linarith)
      have hs : b.repr.symm y = y.ofLp 0 := by rw [← b.sum_repr_symm]; simp [b]
      change Real.exp (-Real.pi * ‖y‖ ^ 2) * _ = Real.exp (-Real.pi * ‖y‖ ^ 2)
      rw [Fin.prod_univ_two, hs, show ⟪(1 : ℝ), 1 + y.ofLp 0⟫ = 1 + y.ofLp 0 by simp,
        ← realSign_mul, realSign_of_pos (mul_self_pos.mpr hy1), mul_one]
    rw [integral_congr_ae hae, integral_exp_neg_pi_norm_sq]
  have hp1 : ∀ i : Fin 2, projPerp {i} v 1 = 0 := fun i ↦ by
    rw [projPerp_def, Submodule.starProjection_eq_self_iff.mpr
      (mem_span (Finset.mem_singleton_self i)), sub_self]
  have hd0 : ∀ j : Fin 2, biorthDualVec s v j = 0 := fun j ↦ by
    rw [biorthDualVec_def, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j)).elim]
    fin_cases j
    · change (‖projPerp (s.erase 0) v 1‖ ^ 2)⁻¹ • projPerp (s.erase 0) v 1 = 0
      rw [show s.erase 0 = {1} by decide, hp1 1, smul_zero]
    · change (‖projPerp (s.erase 1) v 1‖ ^ 2)⁻¹ • projPerp (s.erase 1) v 1 = 0
      rw [show s.erase 1 = {0} by decide, hp1 0, smul_zero]
  have hcomp_s : boostedComplementaryErf s v 1 = 1 := by
    rw [boostedComplementaryErf_def, shiftedBoostedComplementaryErf_def, Finset.sum_eq_single s]
    · simp [hlhs]
    · intro t ht hts
      rcases Finset.exists_of_ssubset (ssubset_of_subset_of_ne (Finset.mem_powerset.mp ht) hts)
        with ⟨j, hjs, hjt⟩
      rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hjs, hjt⟩) (by simp [hd0]), mul_zero]
    · exact fun hs ↦ (hs (Finset.mem_powerset.mpr Subset.rfl)).elim
  have hrhs : (∑ t ∈ s.powerset, boostedComplementaryErf t v 1 *
      ∏ j ∈ s \ t, realSign ⟪projPerp t v 1, (1 : ℝ)⟫) = 2 := by
    rw [show s.powerset = {∅, {0}, {1}, s} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      show s \ {0} = {1} by decide, show s \ {1} = {0} by decide]
    simp [s, hcomp_s, hp1, realSign_of_pos zero_lt_one]; norm_num
  change boostedErf s v 1 = ∑ t ∈ s.powerset, boostedComplementaryErf t v 1 *
    ∏ j ∈ s \ t, realSign ⟪projPerp t v 1, (1 : ℝ)⟫ at hEq
  rw [hlhs, hrhs] at hEq; norm_num at hEq

end GeneralizedError
end
