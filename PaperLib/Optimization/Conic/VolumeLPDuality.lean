module

public import PaperLib.Optimization.Conic.VolumeLP

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Finite-Dimensional Moment–SOS Strong Duality for Volume Relaxations

Proves strong duality (`p_k^\star = d_k^\star`) at every fixed relaxation order `k : ℕ` between the
degree-`2k` Moment SDP primal relaxation and the degree-`2k` Putinar SOS dual relaxation for
Lebesgue volume on compact basic closed semialgebraic sets `K ⊆ B ⊆ ℝⁿ` with nonempty interior
`(interior K).Nonempty`.

The proof works completely in finite-dimensional monomial coefficient coordinates:
1. Nonzero polynomials cannot vanish on a nonempty open box inside `interior S`, so the Lebesgue
   integral functional `L_S(p) = ∫ x in S, eval x p` is strictly positive on every nonzero generator
   `q^2` and `q^2 * g_j` (with `g_j ≠ 0`) of the degree-`2k` truncated quadratic module `Q_{2k}(g)`.
2. Unit-sphere compactness on each finite-dimensional polynomial space shows that the normalized
   generator locus `G_S` with `L_S = 1` is compact; by finite-dimensional Carathéodory
   (`IsCompact.convexHull`), `convexHull ℝ G_S` is compact and misses `0`, so every `L_S`-bounded
   slice `{p ∈ Q_{2k}(g) | L_S p ≤ M}` is compact and `Q_{2k}(g)` is closed.
3. Consequently, the epigraph cone image `{(w - p_K, L_B w + t) | w ∈ Q_{2k}(g_B), p_K ∈ Q_{2k}(g),
   t ≥ 0}` is closed and convex. Separating `(1, α)` for any `α < d_k^\star` via
   `geometric_hahn_banach_point_closed` yields a degree-`2k` primal-feasible pair `(L_μ, L_{μ_hat})`
   with `α < L_μ 1 ≤ p_k^\star`.

## Main declarations

- `MvPolynomial.setIntegral_pos_of_nonneg_of_ne_zero`: strict positivity of `∫ x in S, eval x p`
  for nonzero `p` nonnegative on a compact set `S` with nonempty interior.
- `MvPolynomial.momentPrimalVolumeOptValue_eq_sosDualVolumeOptValue`: fixed-degree Moment–SOS
  strong duality `p_k^\star = d_k^\star` for compact basic closed semialgebraic `K ⊆ B` with
  `(interior K).Nonempty`.
- `MvPolynomial.tendsto_momentPrimalVolumeOptValue`: convergence `p_k^\star → volume.real K` as
  `k → ∞` under Archimedean quadratic modules and `(interior K).Nonempty`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace MvPolynomial

section FixedDegreeStrongDuality

variable {n : ℕ}

/-- A nonzero multivariate polynomial `p` that is nonnegative on a compact set `S ⊆ ℝⁿ` with
nonempty interior has strictly positive Lebesgue integral `0 < ∫ x in S, eval x p`. -/
public theorem setIntegral_pos_of_nonneg_of_ne_zero {S : Set (Fin n → ℝ)} (hS_comp : IsCompact S)
    (hS_int : (interior S).Nonempty) {p : MvPolynomial (Fin n) ℝ}
    (hp_nonneg : ∀ x ∈ S, 0 ≤ eval x p) (hp_ne : p ≠ 0) :
    0 < ∫ x in S, eval x p := by
  obtain ⟨x₀, hx₀⟩ := hS_int
  have hS_nhds : interior S ∈ 𝓝 x₀ := isOpen_interior.mem_nhds hx₀
  rw [nhds_pi, Filter.mem_pi'] at hS_nhds
  obtain ⟨I_set, t, ht, htsub⟩ := hS_nhds
  choose a b hab hIoo using fun i : Fin n ↦ mem_nhds_iff_exists_Ioo_subset.mp (ht i)
  have hpos_pt : ∃ x ∈ interior S, 0 < eval x p := by
    by_contra hall
    push Not at hall
    apply hp_ne
    refine MvPolynomial.funext_set (fun i ↦ Ioo (a i) (b i))
      (fun i ↦ Set.Ioo_infinite ((hab i).1.trans (hab i).2)) fun x hx ↦ ?_
    have hx_int : x ∈ interior S := htsub fun i _ ↦ hIoo i (hx i trivial)
    rw [map_zero]
    exact le_antisymm (hall x hx_int) (hp_nonneg x (interior_subset hx_int))
  obtain ⟨x₁, hx₁_int, hx₁_pos⟩ := hpos_pt
  let U : Set (Fin n → ℝ) := interior S ∩ {x | eval x₁ p / 2 < eval x p}
  have hU_open : IsOpen U :=
    isOpen_interior.inter (isOpen_lt continuous_const (continuous_eval p))
  have hU_ne : U.Nonempty := ⟨x₁, hx₁_int, by dsimp; linarith⟩
  have hU_sub : U ⊆ S := inter_subset_left.trans interior_subset
  have hS_fin : volume S ≠ ⊤ := hS_comp.measure_lt_top.ne
  have hU_fin : volume U ≠ ⊤ := ne_top_of_le_ne_top hS_fin (measure_mono hU_sub)
  have hU_pos : 0 < volume.real U :=
    ENNReal.toReal_pos (hU_open.measure_pos volume hU_ne).ne' hU_fin
  have hp_int : IntegrableOn (fun x ↦ eval x p) S volume :=
    (continuous_eval p).continuousOn.integrableOn_compact hS_comp
  have hstep1 : (eval x₁ p / 2) * volume.real U ≤ ∫ x in U, eval x p := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := hU_fin)) (hp_int.mono_set hU_sub)
      hU_open.measurableSet fun x hx ↦ hx.2.le
  have hstep2 : ∫ x in U, eval x p ≤ ∫ x in S, eval x p :=
    setIntegral_mono_set hp_int
      (ae_restrict_of_forall_mem hS_comp.isClosed.measurableSet hp_nonneg) hU_sub.eventuallySubset
  have hprod_pos : 0 < (eval x₁ p / 2) * volume.real U := mul_pos (half_pos hx₁_pos) hU_pos
  linarith

private abbrev MonIdx (n d : ℕ) := {α : Fin n →₀ ℕ // α.sum (fun _ e ↦ e) ≤ d}

private noncomputable instance instFintypeMonIdx (n d : ℕ) : Fintype (MonIdx n d) := by
  have hfin : Finite {s : Fin n →₀ ℕ | s.sum (fun _ e ↦ e) ≤ d} := by
    have hdeg : Finite {f : Fin n →₀ ℕ | ∀ i, f i ≤ d} :=
      ((Set.Finite.pi' fun _ ↦ Set.finite_le_nat d).preimage
        DFunLike.coe_injective.injOn).to_subtype
    rw [Set.finite_coe_iff] at hdeg ⊢
    exact hdeg.subset fun s hs i ↦ (eq_or_ne (s i) 0).elim
      (fun h ↦ h.trans_le d.zero_le) fun h ↦
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h)).trans hs
  exact Fintype.ofFinite _

/-- Coefficient coordinate map `MvPolynomial (Fin n) ℝ →ₗ[ℝ] (MonIdx n d → ℝ)`. -/
private noncomputable def truncCoord (n d : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] (MonIdx n d → ℝ) where
  toFun p α := p.coeff α.1
  map_add' p q := by
    ext α
    change (p + q).coeff α.1 = p.coeff α.1 + q.coeff α.1
    rw [AddMonoidAlgebra.coeff_add]; rfl
  map_smul' c p := by
    ext α
    exact (coeff_smul α.1 c p).trans (smul_eq_mul c _)

/-- Reconstruction map `(MonIdx n d → ℝ) →ₗ[ℝ] MvPolynomial (Fin n) ℝ`. -/
private noncomputable def ofTruncCoord (n d : ℕ) :
    (MonIdx n d → ℝ) →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun v := ∑ α : MonIdx n d, monomial α.1 (v α)
  map_add' u v := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_monomial]

private lemma totalDegree_ofTruncCoord_le (n d : ℕ) (v : MonIdx n d → ℝ) :
    (ofTruncCoord n d v).totalDegree ≤ d := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ ↦ ?_)
  exact (totalDegree_monomial_le α.1 (v α)).trans α.2

private lemma truncCoord_ofTruncCoord (n d : ℕ) (v : MonIdx n d → ℝ) :
    truncCoord n d (ofTruncCoord n d v) = v := by
  classical
  ext α
  change (∑ β : MonIdx n d, monomial β.1 (v β)).coeff α.1 = v α
  rw [coeff_sum, Finset.sum_eq_single α]
  · simp [coeff_monomial]
  · intro β _ hβα
    rw [coeff_monomial]
    exact ite_eq_right_iff.mpr fun h ↦ (hβα (Subtype.ext h)).elim
  · intro h; exact (h (Finset.mem_univ α)).elim

private lemma ofTruncCoord_truncCoord {d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) :
    ofTruncCoord n d (truncCoord n d p) = p := by
  classical
  ext γ
  change (∑ β : MonIdx n d, monomial β.1 (p.coeff β.1)).coeff γ = p.coeff γ
  rw [coeff_sum]
  by_cases hγ : γ.sum (fun _ e ↦ e) ≤ d
  · rw [Finset.sum_eq_single (⟨γ, hγ⟩ : MonIdx n d)]
    · simp [coeff_monomial]
    · intro β _ hβ
      rw [coeff_monomial]
      exact ite_eq_right_iff.mpr fun h ↦ (hβ (Subtype.ext h)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero fun β _ ↦ by
      rw [coeff_monomial]
      exact ite_eq_right_iff.mpr fun h ↦ (hγ (h ▸ β.2)).elim]
    symm
    by_contra hne
    have hmem : γ ∈ p.support := mem_support_iff.mpr hne
    exact hγ ((Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem).trans hp)

private lemma ofTruncCoord_injective (n d : ℕ) : Function.Injective (ofTruncCoord n d) :=
  Function.LeftInverse.injective (truncCoord_ofTruncCoord n d)

private lemma totalDegree_le_of_memTruncatedQuadraticModule {J : Type*} [Fintype J] {d : ℕ}
    {g : J → MvPolynomial (Fin n) ℝ} {p : MvPolynomial (Fin n) ℝ}
    (hp : MemTruncatedQuadraticModule d g p) : p.totalDegree ≤ d := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp
  refine (totalDegree_add _ _).trans (max_le hs₀.totalDegree_le ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  obtain ⟨_, q, hq, hsj⟩ := hs j
  rw [hsj, Finset.sum_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (totalDegree_pow _ 2) _).trans (hq i))

private lemma MemTruncatedQuadraticModule.add {J : Type*} [Fintype J] {d : ℕ}
    {g : J → MvPolynomial (Fin n) ℝ} {p₁ p₂ : MvPolynomial (Fin n) ℝ}
    (h₁ : MemTruncatedQuadraticModule d g p₁) (h₂ : MemTruncatedQuadraticModule d g p₂) :
    MemTruncatedQuadraticModule d g (p₁ + p₂) := by
  obtain ⟨s₀₁, s₁, hs₀₁, hs₁, rfl⟩ := h₁
  obtain ⟨s₀₂, s₂, hs₀₂, hs₂, rfl⟩ := h₂
  refine ⟨s₀₁ + s₀₂, fun j ↦ s₁ j + s₂ j, hs₀₁.add hs₀₂, fun j ↦ ?_,
    by simp only [add_mul, Finset.sum_add_distrib]; abel⟩
  obtain ⟨m₁, q₁, hq₁, hs₁j⟩ := hs₁ j
  obtain ⟨m₂, q₂, hq₂, hs₂j⟩ := hs₂ j
  refine ⟨m₁ + m₂, Fin.append q₁ q₂, Fin.addCases
    (fun a ↦ by simpa [Fin.append_left] using hq₁ a)
    (fun a ↦ by simpa [Fin.append_right] using hq₂ a), ?_⟩
  dsimp only
  rw [hs₁j, hs₂j, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

private lemma MemTruncatedQuadraticModule.smul {J : Type*} [Fintype J] {d : ℕ}
    {g : J → MvPolynomial (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial (Fin n) ℝ}
    (hp : MemTruncatedQuadraticModule d g p) : MemTruncatedQuadraticModule d g (c • p) := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp
  refine ⟨C c * s₀, fun j ↦ C c * s j, hs₀.C_mul hc, fun j ↦ ?_, ?_⟩
  · obtain ⟨m, q, hq, hsj⟩ := hs j
    refine ⟨m, fun i ↦ C (Real.sqrt c) * q i, fun i ↦ ?_, ?_⟩
    · exact Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 ((totalDegree_mul _ _).trans (by simp))) _ |>.trans (hq i)
    · dsimp only
      rw [hsj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, ← map_pow, Real.sq_sqrt hc]
  · rw [smul_eq_C_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma memTruncatedQuadraticModule_sq {J : Type*} [Fintype J] {d : ℕ}
    (g : J → MvPolynomial (Fin n) ℝ) {q : MvPolynomial (Fin n) ℝ} (hq : 2 * q.totalDegree ≤ d) :
    MemTruncatedQuadraticModule d g (q ^ 2) :=
  ⟨q ^ 2, fun _ ↦ 0, isSumOfSquaresOfDegree_sq hq,
    fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩

private lemma memTruncatedQuadraticModule_sq_mul {J : Type*} [Fintype J] {d : ℕ}
    (g : J → MvPolynomial (Fin n) ℝ) (j₀ : J) {q : MvPolynomial (Fin n) ℝ}
    (hq : 2 * q.totalDegree + (g j₀).totalDegree ≤ d) :
    MemTruncatedQuadraticModule d g (q ^ 2 * g j₀) := by
  classical
  refine ⟨0, fun j ↦ if j = j₀ then q ^ 2 else 0, isSumOfSquaresOfDegree_zero d, fun j ↦ ?_,
    by simp⟩
  by_cases hj : j = j₀
  · subst hj; exact ⟨1, fun _ ↦ q, fun _ ↦ hq, by simp⟩
  · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp [hj]⟩

private lemma ofTruncCoord_sq_mul_expand (r : ℕ) (h : MvPolynomial (Fin n) ℝ)
    (v : MonIdx n r → ℝ) :
    (ofTruncCoord n r v) ^ 2 * h =
      ∑ α : MonIdx n r, ∑ β : MonIdx n r,
        (v α * v β) • (monomial α.1 1 * monomial β.1 1 * h) := by
  simp only [ofTruncCoord, LinearMap.coe_mk, AddHom.coe_mk, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [smul_eq_C_mul, ← mul_assoc, ← mul_assoc]
  have hm (γ : Fin n →₀ ℕ) (c : ℝ) : monomial γ c = C c * monomial γ 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hm α.1 (v α), hm β.1 (v β), map_mul]; ring

/-- Coordinate continuity of the quadratic multiplication-and-truncation map
`u ↦ truncCoord ((ofTruncCoord u)^2 * h)`. -/
private lemma continuous_sq_mul_coord (d r : ℕ) (h : MvPolynomial (Fin n) ℝ) :
    Continuous (fun u : MonIdx n r → ℝ ↦
      truncCoord n d ((ofTruncCoord n r u) ^ 2 * h)) := by
  have hfun : (fun u : MonIdx n r → ℝ ↦ truncCoord n d ((ofTruncCoord n r u) ^ 2 * h)) =
      fun u ↦ ∑ α : MonIdx n r, ∑ β : MonIdx n r,
        (u α * u β) • truncCoord n d (monomial α.1 1 * monomial β.1 1 * h) := by
    funext u
    rw [ofTruncCoord_sq_mul_expand r h u, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ ↦ map_smul _ _ _
  rw [hfun]
  fun_prop

/-- Compactness of a single normalized generator slice
`{truncCoord (q^2 * h) | deg q ≤ r, L (q^2 * h) = 1}` when `L (q^2 * h) > 0` for `q ≠ 0`. -/
private lemma isCompact_normalized_sq_mul_image (d r : ℕ) (h : MvPolynomial (Fin n) ℝ)
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (hL_pos : ∀ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ r → q ≠ 0 → 0 < L (q ^ 2 * h)) :
    IsCompact {v : MonIdx n d → ℝ |
      ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ r ∧
        L (q ^ 2 * h) = 1 ∧ v = truncCoord n d (q ^ 2 * h)} := by
  let Φ : (MonIdx n r → ℝ) → (MonIdx n d → ℝ) :=
    fun u ↦ truncCoord n d ((ofTruncCoord n r u) ^ 2 * h)
  let ψ : (MonIdx n r → ℝ) → ℝ := fun u ↦ L ((ofTruncCoord n r u) ^ 2 * h)
  have hΦ_cont : Continuous Φ := continuous_sq_mul_coord d r h
  have hψ_cont : Continuous ψ := by
    have hfun : ψ = fun u ↦ ∑ α : MonIdx n r, ∑ β : MonIdx n r,
        (u α * u β) * L (monomial α.1 1 * monomial β.1 1 * h) := by
      funext u; dsimp [ψ]
      rw [ofTruncCoord_sq_mul_expand r h u, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hfun]; fun_prop
  have hψ_pos (u : MonIdx n r → ℝ) (hu : u ≠ 0) : 0 < ψ u :=
    hL_pos (ofTruncCoord n r u) (totalDegree_ofTruncCoord_le n r u)
      fun h0 ↦ hu (ofTruncCoord_injective n r (h0.trans (map_zero _).symm))
  have hψ_smul (c : ℝ) (u : MonIdx n r → ℝ) : ψ (c • u) = c ^ 2 * ψ u := by
    dsimp [ψ]; rw [map_smul, smul_pow, smul_mul_assoc, map_smul, smul_eq_mul]
  let U : Set (MonIdx n r → ℝ) := {u | ψ u = 1}
  have hU_closed : IsClosed U := isClosed_eq hψ_cont continuous_const
  have hU_bdd : Bornology.IsBounded U := by
    let S₁ : Set (MonIdx n r → ℝ) := Metric.sphere (0 : MonIdx n r → ℝ) 1
    rcases S₁.eq_empty_or_nonempty with hS₁_empty | hS₁_ne
    · rw [Metric.isBounded_iff]
      refine ⟨0, fun x hx _ _ ↦ ?_⟩
      have hx0 : x = 0 := by
        by_contra hne
        have hmem : (‖x‖⁻¹ • x) ∈ S₁ := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        rw [hS₁_empty] at hmem; exact hmem
      have : ψ 0 = 0 := by simp [ψ]
      have hx1 : ψ x = 1 := hx
      rw [hx0, this] at hx1; norm_num at hx1
    · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        (isCompact_sphere (0 : MonIdx n r → ℝ) 1).exists_isMinOn hS₁_ne hψ_cont.continuousOn
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
        have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
        rw [h0, norm_zero] at h1; norm_num at h1
      have hm_pos : 0 < ψ u₀ := hψ_pos u₀ hu₀_ne
      rw [isBounded_iff_forall_norm_le]
      refine ⟨Real.sqrt (ψ u₀)⁻¹, fun u hu ↦ ?_⟩
      rcases eq_or_ne u 0 with rfl | hu_ne
      · rw [norm_zero]; exact Real.sqrt_nonneg _
      · have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        have hunit : ‖u‖⁻¹ • u ∈ S₁ := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
        have hmin_le : ψ u₀ ≤ ψ (‖u‖⁻¹ • u) := hu₀_min hunit
        rw [hψ_smul, hu, mul_one, inv_pow] at hmin_le
        have hsq_le : ‖u‖ ^ 2 ≤ (ψ u₀)⁻¹ := by
          rw [le_inv_comm₀ (sq_pos_of_pos hn_pos) hm_pos]; exact hmin_le
        calc ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq hn_pos.le).symm
          _ ≤ Real.sqrt (ψ u₀)⁻¹ := Real.sqrt_le_sqrt hsq_le
  have hU_comp : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
  have heq : {v : MonIdx n d → ℝ |
      ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ r ∧
        L (q ^ 2 * h) = 1 ∧ v = truncCoord n d (q ^ 2 * h)} = Φ '' U := by
    ext v; constructor
    · rintro ⟨q, hq, hLq, rfl⟩
      refine ⟨truncCoord n r q, ?_, ?_⟩
      · change L ((ofTruncCoord n r (truncCoord n r q)) ^ 2 * h) = 1
        rw [ofTruncCoord_truncCoord hq]; exact hLq
      · change truncCoord n d ((ofTruncCoord n r (truncCoord n r q)) ^ 2 * h) = _
        rw [ofTruncCoord_truncCoord hq]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨ofTruncCoord n r u, totalDegree_ofTruncCoord_le n r u, hu, rfl⟩
  rw [heq]; exact hU_comp.image hΦ_cont

/-- Normalized generator set for the degree-`2k` truncated quadratic module in monomial
coordinates, normalized to have `L_S`-integral equal to `1`. -/
private def normalizedQMGen {J : Type*} (k : ℕ) (g : J → MvPolynomial (Fin n) ℝ)
    (LS : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) : Set (MonIdx n (2 * k) → ℝ) :=
  {v | ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ k ∧
      LS (q ^ 2 * 1) = 1 ∧ v = truncCoord n (2 * k) (q ^ 2 * 1)} ∪
    ⋃ j : J,
      {v | g j ≠ 0 ∧ (g j).totalDegree ≤ 2 * k ∧
        ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ (2 * k - (g j).totalDegree) / 2 ∧
          LS (q ^ 2 * g j) = 1 ∧ v = truncCoord n (2 * k) (q ^ 2 * g j)}

/-- Every element of `MemTruncatedQuadraticModule (2 * k) g` either vanishes or has strictly
positive `L_S`-integral and projects along its ray into `convexHull ℝ (normalizedQMGen k g LS)`. -/
private lemma cone_ray_of_memTruncatedQuadraticModule {J : Type*} [Fintype J] (k : ℕ)
    {g : J → MvPolynomial (Fin n) ℝ} (hS_comp : IsCompact (basicClosedSet (Set.range g)))
    (hS_int : (interior (basicClosedSet (Set.range g))).Nonempty)
    {p : MvPolynomial (Fin n) ℝ} (hp : MemTruncatedQuadraticModule (2 * k) g p) :
    let d := 2 * k
    let LS := setIntegralRieszFunctional volume hS_comp hS_comp.measure_lt_top.ne
    let G := normalizedQMGen k g LS
    (p = 0 ∧ LS p = 0) ∨ (0 < LS p ∧ (LS p)⁻¹ • truncCoord n d p ∈ convexHull ℝ G) := by
  intro d LS G
  obtain ⟨s₀, s, ⟨m₀, q₀, hq₀, rfl⟩, hs, rfl⟩ := hp
  have hcomb : ∀ (a b : MvPolynomial (Fin n) ℝ),
      ((a = 0 ∧ LS a = 0) ∨ (0 < LS a ∧ (LS a)⁻¹ • truncCoord n d a ∈ convexHull ℝ G)) →
      ((b = 0 ∧ LS b = 0) ∨ (0 < LS b ∧ (LS b)⁻¹ • truncCoord n d b ∈ convexHull ℝ G)) →
      ((a + b = 0 ∧ LS (a + b) = 0) ∨
        (0 < LS (a + b) ∧ (LS (a + b))⁻¹ • truncCoord n d (a + b) ∈ convexHull ℝ G)) := by
    intro a b ha hb
    rcases ha with ⟨rfl, _⟩ | ⟨hLa, haH⟩
    · simpa using hb
    · rcases hb with ⟨rfl, _⟩ | ⟨hLb, hbH⟩
      · simpa using Or.inr ⟨hLa, haH⟩
      · right
        have hLab : 0 < LS (a + b) := by rw [map_add]; linarith
        refine ⟨hLab, ?_⟩
        have hconv := convex_convexHull ℝ G haH hbH
          (a := LS a / LS (a + b)) (b := LS b / LS (a + b))
          (div_nonneg hLa.le hLab.le) (div_nonneg hLb.le hLab.le)
          (by rw [← add_div, ← map_add, div_self hLab.ne'])
        have heq : (LS a / LS (a + b)) • ((LS a)⁻¹ • truncCoord n d a) +
            (LS b / LS (a + b)) • ((LS b)⁻¹ • truncCoord n d b) =
            (LS (a + b))⁻¹ • truncCoord n d (a + b) := by
          have hc₁ : LS a / LS (a + b) * (LS a)⁻¹ = (LS (a + b))⁻¹ := by
            have := hLa.ne'; field_simp
          have hc₂ : LS b / LS (a + b) * (LS b)⁻¹ = (LS (a + b))⁻¹ := by
            have := hLb.ne'; field_simp
          rw [smul_smul, smul_smul, hc₁, hc₂, ← smul_add, ← map_add]
        rwa [heq] at hconv
  have hsum_fin : ∀ (m : ℕ) (f : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ i : Fin m, (f i = 0 ∧ LS (f i) = 0) ∨
        (0 < LS (f i) ∧ (LS (f i))⁻¹ • truncCoord n d (f i) ∈ convexHull ℝ G)) →
      ((∑ i : Fin m, f i = 0 ∧ LS (∑ i : Fin m, f i) = 0) ∨
        (0 < LS (∑ i : Fin m, f i) ∧
          (LS (∑ i : Fin m, f i))⁻¹ • truncCoord n d (∑ i : Fin m, f i) ∈ convexHull ℝ G)) := by
    intro m f hf
    induction m with
    | zero => left; simp
    | succ m ih =>
      rw [Fin.sum_univ_succ]
      exact hcomb _ _ (hf 0) (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)
  have hsum_J : ∀ (t : Finset J) (f : J → MvPolynomial (Fin n) ℝ),
      (∀ j ∈ t, (f j = 0 ∧ LS (f j) = 0) ∨
        (0 < LS (f j) ∧ (LS (f j))⁻¹ • truncCoord n d (f j) ∈ convexHull ℝ G)) →
      ((∑ j ∈ t, f j = 0 ∧ LS (∑ j ∈ t, f j) = 0) ∨
        (0 < LS (∑ j ∈ t, f j) ∧
          (LS (∑ j ∈ t, f j))⁻¹ • truncCoord n d (∑ j ∈ t, f j) ∈ convexHull ℝ G)) := by
    classical
    intro t f hf
    induction t using Finset.induction_on with
    | empty => left; simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat]
      exact hcomb _ _ (hf a (Finset.mem_insert_self a t))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  refine hcomb _ _ (hsum_fin m₀ (fun i ↦ q₀ i ^ 2) fun i ↦ ?_)
    (hsum_J Finset.univ (fun j ↦ s j * g j) fun j _ ↦ ?_)
  · by_cases hq : q₀ i = 0
    · left; simp [hq]
    · right
      have hpos : 0 < LS (q₀ i ^ 2) := by
        rw [setIntegralRieszFunctional_apply]
        exact setIntegral_pos_of_nonneg_of_ne_zero hS_comp hS_int
          (fun x _ ↦ by rw [map_pow]; exact sq_nonneg _) (pow_ne_zero 2 hq)
      refine ⟨hpos, subset_convexHull ℝ G (Or.inl ?_)⟩
      let q' : MvPolynomial (Fin n) ℝ := C (Real.sqrt (LS (q₀ i ^ 2))⁻¹) * q₀ i
      have hq'_deg : q'.totalDegree ≤ k := by
        have h1 : (q₀ i).totalDegree ≤ k := by have := hq₀ i; omega
        exact ((totalDegree_mul _ _).trans (by simp)).trans h1
      have hq'_sq : q' ^ 2 * 1 = (LS (q₀ i ^ 2))⁻¹ • q₀ i ^ 2 := by
        dsimp [q']
        rw [mul_one, mul_pow, ← map_pow, Real.sq_sqrt (inv_nonneg.mpr hpos.le), smul_eq_C_mul]
      refine ⟨q', hq'_deg, ?_, ?_⟩
      · rw [hq'_sq, map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
      · rw [hq'_sq, map_smul]
  · obtain ⟨mj, qj, hqj, hsj⟩ := hs j
    rw [hsj, Finset.sum_mul]
    refine hsum_fin mj (fun i ↦ qj i ^ 2 * g j) fun i ↦ ?_
    by_cases hgj : g j = 0
    · left; simp [hgj]
    · by_cases hqi : qj i = 0
      · left; simp [hqi]
      · right
        have hpos : 0 < LS (qj i ^ 2 * g j) := by
          rw [setIntegralRieszFunctional_apply]
          exact setIntegral_pos_of_nonneg_of_ne_zero hS_comp hS_int
            (fun x hx ↦ by
              rw [map_mul, map_pow]; exact mul_nonneg (sq_nonneg _) (hx _ ⟨j, rfl⟩))
            (mul_ne_zero (pow_ne_zero 2 hqi) hgj)
        refine ⟨hpos, subset_convexHull ℝ G (Or.inr (mem_iUnion.mpr ⟨j, hgj, ?_, ?_⟩))⟩
        · have := hqj i; omega
        · let q' : MvPolynomial (Fin n) ℝ := C (Real.sqrt (LS (qj i ^ 2 * g j))⁻¹) * qj i
          have hq'_deg : q'.totalDegree ≤ (d - (g j).totalDegree) / 2 := by
            have h1 : (qj i).totalDegree ≤ (d - (g j).totalDegree) / 2 := by
              have := hqj i; omega
            exact ((totalDegree_mul _ _).trans (by simp)).trans h1
          have hq'_sq : q' ^ 2 * g j = (LS (qj i ^ 2 * g j))⁻¹ • (qj i ^ 2 * g j) := by
            dsimp [q']
            rw [mul_pow, ← map_pow, Real.sq_sqrt (inv_nonneg.mpr hpos.le), mul_assoc,
              smul_eq_C_mul]
          refine ⟨q', hq'_deg, ?_, ?_⟩
          · rw [hq'_sq, map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
          · rw [hq'_sq, map_smul]

/-- Closedness and `L_S`-bounded slice compactness of the degree-`2k` truncated quadratic module in
monomial coordinates when `S = basicClosedSet (Set.range g)` is compact with nonempty interior. -/
private lemma isClosed_and_compact_slices_memTruncatedQuadraticModule {J : Type*} [Fintype J]
    (k : ℕ) {g : J → MvPolynomial (Fin n) ℝ}
    (hS_comp : IsCompact (basicClosedSet (Set.range g)))
    (hS_int : (interior (basicClosedSet (Set.range g))).Nonempty) :
    let d := 2 * k
    let LS := setIntegralRieszFunctional volume hS_comp hS_comp.measure_lt_top.ne
    let Q : Set (MonIdx n d → ℝ) :=
      {v | MemTruncatedQuadraticModule d g (ofTruncCoord n d v)}
    IsClosed Q ∧ ∀ M : ℝ, IsCompact {v ∈ Q | LS (ofTruncCoord n d v) ≤ M} := by
  classical
  intro d LS Q
  let LS_coord : (MonIdx n d → ℝ) →ₗ[ℝ] ℝ := LS.comp (ofTruncCoord n d)
  have hLS_cont : Continuous LS_coord := LinearMap.continuous_of_finiteDimensional LS_coord
  let G : Set (MonIdx n d → ℝ) := normalizedQMGen k g LS
  have hG_comp : IsCompact G := by
    refine (isCompact_normalized_sq_mul_image d k 1 LS fun q _ hq_ne ↦ by
        rw [mul_one, setIntegralRieszFunctional_apply]
        exact setIntegral_pos_of_nonneg_of_ne_zero hS_comp hS_int
          (fun x _ ↦ by rw [map_pow]; exact sq_nonneg _) (pow_ne_zero 2 hq_ne)).union
      (isCompact_iUnion fun j ↦ ?_)
    by_cases hj : g j ≠ 0 ∧ (g j).totalDegree ≤ d
    · have heq : {v : MonIdx n d → ℝ | g j ≠ 0 ∧ (g j).totalDegree ≤ d ∧
          ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ (d - (g j).totalDegree) / 2 ∧
            LS (q ^ 2 * g j) = 1 ∧ v = truncCoord n d (q ^ 2 * g j)} =
          {v | ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ (d - (g j).totalDegree) / 2 ∧
            LS (q ^ 2 * g j) = 1 ∧ v = truncCoord n d (q ^ 2 * g j)} := by
        ext v; simp [hj]
      rw [heq]
      exact isCompact_normalized_sq_mul_image d ((d - (g j).totalDegree) / 2) (g j) LS
        fun q _ hq_ne ↦ by
          rw [setIntegralRieszFunctional_apply]
          exact setIntegral_pos_of_nonneg_of_ne_zero hS_comp hS_int
            (fun x hx ↦ by rw [map_mul, map_pow]; exact mul_nonneg (sq_nonneg _) (hx _ ⟨j, rfl⟩))
            (mul_ne_zero (pow_ne_zero 2 hq_ne) hj.1)
    · have hempty : {v : MonIdx n d → ℝ | g j ≠ 0 ∧ (g j).totalDegree ≤ d ∧
          ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ (d - (g j).totalDegree) / 2 ∧
            LS (q ^ 2 * g j) = 1 ∧ v = truncCoord n d (q ^ 2 * g j)} = ∅ := by
        ext v; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩; exact hj ⟨h1, h2⟩
      rw [hempty]; exact isCompact_empty
  have hH_comp : IsCompact (convexHull ℝ G) := hG_comp.convexHull
  have hG_sub_Q : G ⊆ Q := by
    intro v hv
    rcases hv with ⟨q, hq, _, rfl⟩ | hv_u
    · change MemTruncatedQuadraticModule d g (ofTruncCoord n d (truncCoord n d (q ^ 2 * 1)))
      have hdeg : (q ^ 2 * 1).totalDegree ≤ d := by
        rw [mul_one]; exact (totalDegree_pow q 2).trans (by omega)
      rw [ofTruncCoord_truncCoord hdeg, mul_one]
      exact memTruncatedQuadraticModule_sq g (by omega)
    · obtain ⟨j, _, hgj_deg, q, hq, _, rfl⟩ := mem_iUnion.mp hv_u
      have h2q : 2 * q.totalDegree + (g j).totalDegree ≤ d := by omega
      have hdeg : (q ^ 2 * g j).totalDegree ≤ d :=
        (totalDegree_mul _ _).trans ((Nat.add_le_add_right (totalDegree_pow q 2) _).trans h2q)
      change MemTruncatedQuadraticModule d g (ofTruncCoord n d (truncCoord n d (q ^ 2 * g j)))
      rw [ofTruncCoord_truncCoord hdeg]
      exact memTruncatedQuadraticModule_sq_mul g j h2q
  have hG_LS_one : ∀ v ∈ G, LS_coord v = 1 := by
    intro v hv
    rcases hv with ⟨q, hq, hLq, rfl⟩ | hv_u
    · have hdeg : (q ^ 2 * 1).totalDegree ≤ d := by
        rw [mul_one]; exact (totalDegree_pow q 2).trans (by omega)
      change LS (ofTruncCoord n d (truncCoord n d (q ^ 2 * 1))) = 1
      rw [ofTruncCoord_truncCoord hdeg]; exact hLq
    · obtain ⟨j, _, hgj_deg, q, hq, hLq, rfl⟩ := mem_iUnion.mp hv_u
      have h2q : 2 * q.totalDegree + (g j).totalDegree ≤ d := by omega
      have hdeg : (q ^ 2 * g j).totalDegree ≤ d :=
        (totalDegree_mul _ _).trans ((Nat.add_le_add_right (totalDegree_pow q 2) _).trans h2q)
      change LS (ofTruncCoord n d (truncCoord n d (q ^ 2 * g j))) = 1
      rw [ofTruncCoord_truncCoord hdeg]; exact hLq
  have hQ_conv : Convex ℝ Q := fun v₁ hv₁ v₂ hv₂ a b ha hb _ ↦ by
    change MemTruncatedQuadraticModule d g (ofTruncCoord n d (a • v₁ + b • v₂))
    rw [map_add, map_smul, map_smul]; exact (hv₁.smul ha).add (hv₂.smul hb)
  have hH_sub_Q : convexHull ℝ G ⊆ Q := convexHull_min hG_sub_Q hQ_conv
  have hH_LS_one : ∀ u ∈ convexHull ℝ G, LS_coord u = 1 := fun u hu ↦ by
    have haff : convexHull ℝ G ⊆ {x | LS_coord x = 1} :=
      convexHull_min hG_LS_one ((convex_singleton (1 : ℝ)).linear_preimage LS_coord)
    exact haff hu
  have hslice_comp (M : ℝ) : IsCompact {v ∈ Q | LS_coord v ≤ M} := by
    rcases lt_or_ge M 0 with hM_neg | hM_nonneg
    · have hempty : {v ∈ Q | LS_coord v ≤ M} = ∅ := by
        ext v; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hv
        have hnn : 0 ≤ LS_coord v := setIntegral_nonneg hS_comp.isClosed.measurableSet fun x hx ↦
          hv.eval_nonneg_of_mem_basicClosedSet hx
        linarith
      rw [hempty]; exact isCompact_empty
    · let K_M : Set (MonIdx n d → ℝ) :=
        (fun p : ℝ × (MonIdx n d → ℝ) ↦ p.1 • p.2) '' (Icc 0 M ×ˢ convexHull ℝ G)
      have heq : {v ∈ Q | LS_coord v ≤ M} = K_M := by
        ext v; constructor
        · rintro ⟨hvQ, hvM⟩
          rcases cone_ray_of_memTruncatedQuadraticModule k hS_comp hS_int hvQ with
              ⟨h0, _⟩ | ⟨hpos, hmem⟩
          · have hv0 : v = 0 := ofTruncCoord_injective n d (h0.trans (map_zero _).symm)
            have h1_pos : 0 < LS (1 : MvPolynomial (Fin n) ℝ) := by
              rw [setIntegralRieszFunctional_apply]
              exact setIntegral_pos_of_nonneg_of_ne_zero hS_comp hS_int
                (fun _ _ ↦ by simp) one_ne_zero
            let q₁ : MvPolynomial (Fin n) ℝ := C (Real.sqrt (LS 1)⁻¹)
            have hu_mem : truncCoord n d (q₁ ^ 2 * 1) ∈ convexHull ℝ G := by
              refine subset_convexHull ℝ G (Or.inl ⟨q₁, by simp [q₁], ?_, rfl⟩)
              rw [mul_one, show q₁ ^ 2 = (LS 1)⁻¹ • (1 : MvPolynomial (Fin n) ℝ) by
                dsimp [q₁]; rw [← map_pow, Real.sq_sqrt (inv_nonneg.mpr h1_pos.le),
                  smul_eq_C_mul, mul_one], map_smul, smul_eq_mul, inv_mul_cancel₀ h1_pos.ne']
            exact ⟨(0, truncCoord n d (q₁ ^ 2 * 1)), ⟨⟨le_rfl, hM_nonneg⟩, hu_mem⟩,
              by simp [hv0]⟩
          · rw [truncCoord_ofTruncCoord] at hmem
            have hpos' : 0 < LS_coord v := hpos
            refine ⟨(LS_coord v, (LS_coord v)⁻¹ • v), ⟨⟨hpos'.le, hvM⟩, hmem⟩, ?_⟩
            dsimp only; rw [smul_smul, mul_inv_cancel₀ hpos'.ne', one_smul]
        · rintro ⟨⟨r, u⟩, ⟨⟨hr0, hrM⟩, huH⟩, rfl⟩
          refine ⟨by change MemTruncatedQuadraticModule d g (ofTruncCoord n d (r • u))
                     rw [map_smul]; exact (hH_sub_Q huH).smul hr0,
                  by change LS_coord (r • u) ≤ M
                     rw [map_smul, smul_eq_mul, hH_LS_one u huH, mul_one]; exact hrM⟩
      rw [heq]
      exact (isCompact_Icc.prod hH_comp).image (continuous_fst.smul continuous_snd)
  refine ⟨?_, hslice_comp⟩
  rw [← closure_subset_iff_isClosed]
  intro v hv
  let M : ℝ := LS_coord v + 1
  have hv_mem : v ∈ closure {w ∈ Q | LS_coord w ≤ M} := by
    rw [mem_closure_iff_nhds] at hv ⊢
    intro U hU
    have hopen : {w | LS_coord w < M} ∈ 𝓝 v :=
      (isOpen_lt hLS_cont continuous_const).mem_nhds
        (by change LS_coord v < LS_coord v + 1; linarith)
    obtain ⟨w, ⟨hwU, hwM⟩, hwQ⟩ := hv (U ∩ {w | LS_coord w < M}) (Filter.inter_mem hU hopen)
    exact ⟨w, hwU, hwQ, hwM.le⟩
  exact ((hslice_comp M).isClosed.closure_eq ▸ hv_mem).1

/-- Feasibility of the Lebesgue moment pair `(LK, LB - LK)` for the degree-`2k` Moment SDP. -/
private lemma isDegree2kMomentPrimalFeasible_lebesgue_pair {J I : Type*}
    {g : J → MvPolynomial (Fin n) ℝ} {gB : I → MvPolynomial (Fin n) ℝ}
    (hB_comp : IsCompact (basicClosedSet (Set.range gB)))
    (hKB : basicClosedSet (Set.range g) ⊆ basicClosedSet (Set.range gB)) (k : ℕ) :
    let K := basicClosedSet (Set.range g)
    let hK_comp : IsCompact K := hB_comp.of_isClosed_subset (isClosed_basicClosedSet _) hKB
    let LB := setIntegralRieszFunctional volume hB_comp hB_comp.measure_lt_top.ne
    let LK := setIntegralRieszFunctional volume hK_comp hK_comp.measure_lt_top.ne
    IsDegree2kMomentPrimalFeasible k g gB LB LK (LB - LK) := by
  intro K hK_comp LB LK
  let B := basicClosedSet (Set.range gB)
  have hKm := (isClosed_basicClosedSet (Set.range g)).measurableSet
  have hBm := hB_comp.isClosed.measurableSet
  have hdiff_eq (p : MvPolynomial (Fin n) ℝ) : (LB - LK) p = ∫ x in B \ K, eval x p := by
    change (∫ x in B, eval x p) - (∫ x in K, eval x p) = _
    have hintB : IntegrableOn (fun x ↦ eval x p) B volume :=
      (continuous_eval p).continuousOn.integrableOn_compact hB_comp
    have hsplit := setIntegral_union (disjoint_sdiff_self_right (x := K) (y := B))
      (hBm.diff hKm) (hintB.mono_set hKB) (hintB.mono_set sdiff_subset)
    rw [union_sdiff_cancel hKB] at hsplit; linarith
  refine ⟨fun _ _ ↦ by
      rw [setIntegralRieszFunctional_apply]
      exact setIntegral_nonneg hKm fun _ _ ↦ by rw [map_pow]; exact sq_nonneg _,
    fun j _ _ ↦ by
      rw [setIntegralRieszFunctional_apply]
      exact setIntegral_nonneg hKm fun _ hx ↦ by
        rw [map_mul, map_pow]; exact mul_nonneg (sq_nonneg _) (hx _ ⟨j, rfl⟩),
    fun _ _ ↦ by
      rw [hdiff_eq]
      exact setIntegral_nonneg (hBm.diff hKm) fun _ _ ↦ by rw [map_pow]; exact sq_nonneg _,
    fun i _ _ ↦ by
      rw [hdiff_eq]
      exact setIntegral_nonneg (hBm.diff hKm) fun _ hx ↦ by
        rw [map_mul, map_pow]; exact mul_nonneg (sq_nonneg _) (hx.1 _ ⟨i, rfl⟩),
    fun _ _ ↦ by simp⟩

/-- Convexity and closedness of the epigraph cone image
`{(w - p, LB w + t) | w ∈ Q_{2k}(gB), p ∈ Q_{2k}(g), t ≥ 0}` in monomial coordinates. -/
private lemma convex_and_isClosed_epigraph_cone_image {J I : Type*} [Fintype J] [Fintype I]
    {g : J → MvPolynomial (Fin n) ℝ} {gB : I → MvPolynomial (Fin n) ℝ}
    (hB_comp : IsCompact (basicClosedSet (Set.range gB)))
    (hKB : basicClosedSet (Set.range g) ⊆ basicClosedSet (Set.range gB))
    (hK_int : (interior (basicClosedSet (Set.range g))).Nonempty) (k : ℕ) :
    let d := 2 * k
    let LB := setIntegralRieszFunctional volume hB_comp hB_comp.measure_lt_top.ne
    let LB_coord : (MonIdx n d → ℝ) →ₗ[ℝ] ℝ := LB.comp (ofTruncCoord n d)
    let QK : Set (MonIdx n d → ℝ) := {v | MemTruncatedQuadraticModule d g (ofTruncCoord n d v)}
    let QB : Set (MonIdx n d → ℝ) := {v | MemTruncatedQuadraticModule d gB (ofTruncCoord n d v)}
    let C : Set ((MonIdx n d → ℝ) × ℝ) :=
      {z | ∃ w ∈ QB, ∃ p ∈ QK, ∃ t : ℝ, 0 ≤ t ∧ z = (w - p, LB_coord w + t)}
    Convex ℝ C ∧ IsClosed C := by
  intro d LB LB_coord QK QB C
  have hK_comp : IsCompact (basicClosedSet (Set.range g)) :=
    hB_comp.of_isClosed_subset (isClosed_basicClosedSet _) hKB
  have hB_int : (interior (basicClosedSet (Set.range gB))).Nonempty :=
    hK_int.mono (interior_mono hKB)
  obtain ⟨hQK_closed, _⟩ := isClosed_and_compact_slices_memTruncatedQuadraticModule k hK_comp hK_int
  obtain ⟨_, hQB_slice⟩ := isClosed_and_compact_slices_memTruncatedQuadraticModule k hB_comp hB_int
  have hLB_cont : Continuous LB_coord := LinearMap.continuous_of_finiteDimensional LB_coord
  have hLB_nonneg_QB : ∀ w ∈ QB, 0 ≤ LB_coord w := fun w hw ↦ by
    change 0 ≤ ∫ x in basicClosedSet (Set.range gB), eval x (ofTruncCoord n d w)
    exact setIntegral_nonneg hB_comp.isClosed.measurableSet fun _ hx ↦
      hw.eval_nonneg_of_mem_basicClosedSet hx
  refine ⟨?_, ?_⟩
  · rintro _ ⟨w₁, hw₁, p₁, hp₁, t₁, ht₁, rfl⟩ _ ⟨w₂, hw₂, p₂, hp₂, t₂, ht₂, rfl⟩ a b ha hb _
    refine ⟨a • w₁ + b • w₂, ?_, a • p₁ + b • p₂, ?_, a * t₁ + b * t₂, by positivity, ?_⟩
    · change MemTruncatedQuadraticModule d gB (ofTruncCoord n d (a • w₁ + b • w₂))
      rw [map_add, map_smul, map_smul]; exact (hw₁.smul ha).add (hw₂.smul hb)
    · change MemTruncatedQuadraticModule d g (ofTruncCoord n d (a • p₁ + b • p₂))
      rw [map_add, map_smul, map_smul]; exact (hp₁.smul ha).add (hp₂.smul hb)
    · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
        map_add, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] <;> ring
  · rw [← closure_subset_iff_isClosed]
    rintro ⟨u, β⟩ hz
    let M : ℝ := β + 1
    let K_M : Set ((MonIdx n d → ℝ) × ℝ) := {w ∈ QB | LB_coord w ≤ M} ×ˢ Icc 0 M
    have hK_M_comp : IsCompact K_M := (hQB_slice M).prod isCompact_Icc
    let S_M : Set ((MonIdx n d → ℝ) × ℝ) :=
      {z | ∃ q ∈ K_M, q.1 - z.1 ∈ QK ∧ LB_coord q.1 + q.2 = z.2}
    have hSM_closed : IsClosed S_M := by
      let E_M : Set (((MonIdx n d → ℝ) × ℝ) × K_M) :=
        {x | x.2.1.1 - x.1.1 ∈ QK ∧ LB_coord x.2.1.1 + x.2.1.2 = x.1.2}
      have hEM_closed : IsClosed E_M :=
        (hQK_closed.preimage
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).sub
              (continuous_fst.comp continuous_fst))).inter
          (isClosed_eq
            ((hLB_cont.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).add
              (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
            (continuous_snd.comp continuous_fst))
      have : CompactSpace K_M := isCompact_iff_compactSpace.mp hK_M_comp
      have hproj : Prod.fst '' E_M = S_M := by
        ext z; constructor
        · rintro ⟨⟨_, ⟨q, hqK⟩⟩, hmem, rfl⟩; exact ⟨q, hqK, hmem.1, hmem.2⟩
        · rintro ⟨q, hqK, h1, h2⟩; exact ⟨(z, ⟨q, hqK⟩), ⟨h1, h2⟩, rfl⟩
      rw [← hproj]
      exact isClosedMap_fst_of_compactSpace E_M hEM_closed
    have hz_mem : (u, β) ∈ closure S_M := by
      rw [mem_closure_iff_nhds] at hz ⊢
      intro U hU
      have hopen : {z : (MonIdx n d → ℝ) × ℝ | z.2 < M} ∈ 𝓝 (u, β) :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds (by change β < β + 1; linarith)
      obtain ⟨_, ⟨hzU, hzM⟩, w, hwQB, p, hpQK, t, ht0, rfl⟩ :=
        hz (U ∩ {z | z.2 < M}) (Filter.inter_mem hU hopen)
      have hzM' : LB_coord w + t < M := hzM
      have hLBw_nonneg : 0 ≤ LB_coord w := hLB_nonneg_QB w hwQB
      exact ⟨(w - p, LB_coord w + t), hzU, (w, t), ⟨⟨hwQB, by linarith⟩, ⟨ht0, by linarith⟩⟩,
        by simpa using hpQK, rfl⟩
    obtain ⟨⟨w, t⟩, ⟨⟨hwQB, _⟩, ⟨ht0, _⟩⟩, hpQK, hβ⟩ := hSM_closed.closure_eq ▸ hz_mem
    exact ⟨w, hwQB, w - u, hpQK, t, ht0, Prod.ext (by simp) hβ.symm⟩

/-- **Fixed-Degree Moment–SOS Strong Duality**: on compact basic closed semialgebraic sets
`K = basicClosedSet (Set.range g) ⊆ basicClosedSet (Set.range gB) = B ⊆ ℝⁿ` with nonempty interior
`(interior K).Nonempty`, the degree-`2k` Moment SDP primal relaxation and the degree-`2k` Putinar
SOS dual relaxation have zero duality gap:
`momentPrimalVolumeOptValue k g gB LB = sosDualVolumeOptValue k g gB LB`. -/
public theorem momentPrimalVolumeOptValue_eq_sosDualVolumeOptValue
    {J I : Type*} [Fintype J] [Fintype I]
    {g : J → MvPolynomial (Fin n) ℝ} {gB : I → MvPolynomial (Fin n) ℝ}
    (hB_comp : IsCompact (basicClosedSet (Set.range gB)))
    (hKB : basicClosedSet (Set.range g) ⊆ basicClosedSet (Set.range gB))
    (hK_int : (interior (basicClosedSet (Set.range g))).Nonempty) (k : ℕ) :
    let LB := setIntegralRieszFunctional volume hB_comp hB_comp.measure_lt_top.ne
    momentPrimalVolumeOptValue k g gB LB = sosDualVolumeOptValue k g gB LB := by
  intro LB
  let d : ℕ := 2 * k
  have hLeb_feas := isDegree2kMomentPrimalFeasible_lebesgue_pair hB_comp hKB k
  refine le_antisymm
    (momentPrimalVolumeOptValue_le_sosDualVolumeOptValue ⟨_, _, hLeb_feas⟩) ?_
  let QK : Set (MonIdx n d → ℝ) := {v | MemTruncatedQuadraticModule d g (ofTruncCoord n d v)}
  let QB : Set (MonIdx n d → ℝ) := {v | MemTruncatedQuadraticModule d gB (ofTruncCoord n d v)}
  let LB_coord : (MonIdx n d → ℝ) →ₗ[ℝ] ℝ := LB.comp (ofTruncCoord n d)
  let C : Set ((MonIdx n d → ℝ) × ℝ) :=
    {z | ∃ w ∈ QB, ∃ p ∈ QK, ∃ t : ℝ, 0 ≤ t ∧ z = (w - p, LB_coord w + t)}
  obtain ⟨hC_conv, hC_closed⟩ := convex_and_isClosed_epigraph_cone_image hB_comp hKB hK_int k
  refine le_of_forall_lt fun α hα ↦ ?_
  let e₁ : MonIdx n d → ℝ := truncCoord n d 1
  have he₁_notMem : (e₁, α) ∉ C := by
    rintro ⟨w, hwQB, p, hpQK, t, ht0, heq⟩
    have h1 : e₁ = w - p := congrArg Prod.fst heq
    have h2 : α = LB_coord w + t := congrArg Prod.snd heq
    let wPoly : MvPolynomial (Fin n) ℝ := ofTruncCoord n d w
    have hw_sub : wPoly - 1 = ofTruncCoord n d p := by
      have hof := congrArg (ofTruncCoord n d) h1
      rw [ofTruncCoord_truncCoord (by simp : (1 : MvPolynomial (Fin n) ℝ).totalDegree ≤ d),
        map_sub] at hof
      linear_combination -hof
    have hw_feas : IsDegree2kSOSDualFeasible k g gB wPoly :=
      ⟨totalDegree_ofTruncCoord_le n d w, hw_sub.symm ▸ hpQK, hwQB⟩
    have hbdd : BddBelow {r : ℝ | ∃ w : MvPolynomial (Fin n) ℝ,
        IsDegree2kSOSDualFeasible k g gB w ∧ r = LB w} :=
      ⟨_, fun _ ⟨_, hSOS, hr⟩ ↦ hr ▸ momentPrimal_le_sosDual hLeb_feas hSOS⟩
    have hd_le : sosDualVolumeOptValue k g gB LB ≤ LB wPoly := by
      rw [sosDualVolumeOptValue_def]; exact csInf_le hbdd ⟨wPoly, hw_feas, rfl⟩
    have hLB_eq : LB wPoly = LB_coord w := rfl
    linarith
  obtain ⟨f, γ, hf_lt, hf_gt⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed he₁_notMem
  let φ : (MonIdx n d → ℝ) →ₗ[ℝ] ℝ :=
    f.toLinearMap.comp (LinearMap.inl ℝ (MonIdx n d → ℝ) ℝ)
  let c : ℝ := f (0, 1)
  have hf_split (v : MonIdx n d → ℝ) (s : ℝ) : f (v, s) = φ v + c * s := by
    have hpair : (v, s) = (v, 0) + s • ((0 : MonIdx n d → ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hpair]
    rw [map_add, map_smul, smul_eq_mul]
    change f (v, 0) + s * f (0, 1) = f (v, 0) + f (0, 1) * s
    ring
  have hγ_neg : γ < 0 := by
    have h0C : ((0 : MonIdx n d → ℝ), (0 : ℝ)) ∈ C :=
      ⟨0, by simpa [QB] using memTruncatedQuadraticModule_zero d gB,
       0, by simpa [QK] using memTruncatedQuadraticModule_zero d g, 0, le_rfl, by simp⟩
    have h0 := hf_gt _ h0C
    have hf0 : f ((0 : MonIdx n d → ℝ), (0 : ℝ)) = 0 := map_zero f
    linarith
  have hC_nonneg : ∀ z ∈ C, 0 ≤ f z := by
    rintro _ ⟨w, hwQB, p, hpQK, t, ht0, rfl⟩
    by_contra hneg; push Not at hneg
    let s : ℝ := (|γ| + 1) / (-f (w - p, LB_coord w + t))
    have hs_pos : 0 < s := div_pos (by positivity) (by linarith)
    have hsz : s • (w - p, LB_coord w + t) ∈ C :=
      ⟨s • w, by change MemTruncatedQuadraticModule d gB (ofTruncCoord n d (s • w))
                 rw [map_smul]; exact hwQB.smul hs_pos.le,
       s • p, by change MemTruncatedQuadraticModule d g (ofTruncCoord n d (s • p))
                 rw [map_smul]; exact hpQK.smul hs_pos.le,
       s * t, mul_nonneg hs_pos.le ht0, by ext <;> simp [smul_sub, map_smul, smul_eq_mul, mul_add]⟩
    have hgt := hf_gt _ hsz
    rw [map_smul, smul_eq_mul] at hgt
    have hval : s * f (w - p, LB_coord w + t) = -(|γ| + 1) := by
      dsimp [s]; have hne : f (w - p, LB_coord w + t) ≠ 0 := by linarith
      field_simp
    rw [hval] at hgt; linarith [neg_abs_le γ]
  have hc_nonneg : 0 ≤ c := by
    have h1C : ((0 : MonIdx n d → ℝ), (1 : ℝ)) ∈ C :=
      ⟨0, by simpa [QB] using memTruncatedQuadraticModule_zero d gB,
       0, by simpa [QK] using memTruncatedQuadraticModule_zero d g, 1, zero_le_one, by simp⟩
    simpa [c] using hC_nonneg _ h1C
  have hφ_QK : ∀ p ∈ QK, φ p ≤ 0 := fun p hp ↦ by
    have h0 := hC_nonneg (-p, 0)
      ⟨0, by simpa [QB] using memTruncatedQuadraticModule_zero d gB, p, hp, 0, le_rfl, by simp⟩
    rw [hf_split, map_neg, mul_zero, add_zero] at h0; linarith
  have hφ_QB : ∀ w ∈ QB, 0 ≤ φ w + c * LB_coord w := fun w hw ↦ by
    have h0 := hC_nonneg (w, LB_coord w)
      ⟨w, hw, 0, by simpa [QK] using memTruncatedQuadraticModule_zero d g, 0, le_rfl, by simp⟩
    rwa [hf_split] at h0
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le hc_nonneg with hc0 | hpos
    · exfalso
      have he₁_QB : e₁ ∈ QB := by
        change MemTruncatedQuadraticModule d gB (ofTruncCoord n d (truncCoord n d 1))
        rw [ofTruncCoord_truncCoord (by simp : (1 : MvPolynomial (Fin n) ℝ).totalDegree ≤ d)]
        exact memTruncatedQuadraticModule_one d gB
      have hge := hφ_QB e₁ he₁_QB
      rw [← hc0, zero_mul, add_zero] at hge
      rw [hf_split, ← hc0, zero_mul, add_zero] at hf_lt; linarith
    · exact hpos
  let Lμ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ := (-c⁻¹) • (φ.comp (truncCoord n d))
  let Lμ_hat : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ := LB - Lμ
  have hLμ_feas : IsDegree2kMomentPrimalFeasible k g gB LB Lμ Lμ_hat := by
    have hLμ_nonneg_QK {p : MvPolynomial (Fin n) ℝ} (hp : MemTruncatedQuadraticModule d g p) :
        0 ≤ Lμ p := by
      have hp_mem : truncCoord n d p ∈ QK := by
        change MemTruncatedQuadraticModule d g (ofTruncCoord n d (truncCoord n d p))
        rwa [ofTruncCoord_truncCoord (totalDegree_le_of_memTruncatedQuadraticModule hp)]
      change 0 ≤ (-c⁻¹) * φ (truncCoord n d p)
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hc_pos.le))
        (hφ_QK _ hp_mem)
    have hLμ_hat_nonneg_QB {w : MvPolynomial (Fin n) ℝ} (hw : MemTruncatedQuadraticModule d gB w) :
        0 ≤ Lμ_hat w := by
      have hw_deg : w.totalDegree ≤ d := totalDegree_le_of_memTruncatedQuadraticModule hw
      have hw_mem : truncCoord n d w ∈ QB := by
        change MemTruncatedQuadraticModule d gB (ofTruncCoord n d (truncCoord n d w))
        rwa [ofTruncCoord_truncCoord hw_deg]
      have hge := hφ_QB _ hw_mem
      have hLB_eq : LB_coord (truncCoord n d w) = LB w := by
        change LB (ofTruncCoord n d (truncCoord n d w)) = LB w
        rw [ofTruncCoord_truncCoord hw_deg]
      rw [hLB_eq] at hge
      have hdiv := mul_nonneg (inv_nonneg.mpr hc_pos.le) hge
      have hsimp : c⁻¹ * (φ (truncCoord n d w) + c * LB w) = Lμ_hat w := by
        change c⁻¹ * (φ (truncCoord n d w) + c * LB w) = LB w - (-c⁻¹) * φ (truncCoord n d w)
        have := hc_pos.ne'; field_simp; ring
      rwa [hsimp] at hdiv
    refine ⟨fun q hq ↦ hLμ_nonneg_QK (memTruncatedQuadraticModule_sq g (by omega)),
      fun j q hq ↦ hLμ_nonneg_QK (memTruncatedQuadraticModule_sq_mul g j hq),
      fun q hq ↦ hLμ_hat_nonneg_QB (memTruncatedQuadraticModule_sq gB (by omega)),
      fun i q hq ↦ hLμ_hat_nonneg_QB (memTruncatedQuadraticModule_sq_mul gB i hq),
      fun _ _ ↦ by simp [Lμ_hat]⟩
  have hα_lt_Lμ1 : α < Lμ 1 := by
    rw [hf_split] at hf_lt
    have hdiv := mul_lt_mul_of_pos_left (hf_lt.trans hγ_neg) (inv_pos.mpr hc_pos)
    rw [mul_zero] at hdiv
    have hsimp : c⁻¹ * (φ e₁ + c * α) = α - Lμ 1 := by
      change c⁻¹ * (φ e₁ + c * α) = α - (-c⁻¹) * φ e₁
      have := hc_pos.ne'; field_simp; ring
    linarith
  have hbdd_primal : BddAbove {r : ℝ | ∃ L₁ L₂ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ,
      IsDegree2kMomentPrimalFeasible k g gB LB L₁ L₂ ∧ r = L₁ 1} :=
    ⟨LB 1, fun _ ⟨_, _, hM, hr⟩ ↦
      hr ▸ momentPrimal_le_sosDual hM (isDegree2kSOSDualFeasible_one k g gB)⟩
  have hLμ1_le : Lμ 1 ≤ momentPrimalVolumeOptValue k g gB LB := by
    rw [momentPrimalVolumeOptValue_def]
    exact le_csSup hbdd_primal ⟨Lμ, Lμ_hat, hLμ_feas, rfl⟩
  linarith

/-- Convergence of the Moment SDP primal volume hierarchy `p_k^\star → volume.real K` as `k → ∞`
under Archimedean quadratic modules and `(interior K).Nonempty`. -/
public theorem tendsto_momentPrimalVolumeOptValue {J I : Type*} [Finite J] [Finite I]
    {g : J → MvPolynomial (Fin n) ℝ} {gB : I → MvPolynomial (Fin n) ℝ}
    (hArchK : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule)
    (hArchB : (AddSubmonoid.quadraticModuleClosure (Set.range gB)).IsArchimedeanQuadraticModule)
    (hKB : basicClosedSet (Set.range g) ⊆ basicClosedSet (Set.range gB))
    (hK_int : (interior (basicClosedSet (Set.range g))).Nonempty) :
    let hB_comp : IsCompact (basicClosedSet (Set.range gB)) := by
      rw [← basicClosedSet_quadraticModuleClosure (Set.range gB)]
      exact hArchB.isCompact_basicClosedSet
    let LB := setIntegralRieszFunctional volume hB_comp hB_comp.measure_lt_top.ne
    Tendsto (fun k : ℕ ↦ momentPrimalVolumeOptValue k g gB LB)
      atTop (nhds (volume.real (basicClosedSet (Set.range g)))) := by
  have : Fintype J := Fintype.ofFinite J
  have : Fintype I := Fintype.ofFinite I
  intro hB_comp LB
  exact (tendsto_sosDualVolumeOptValue hArchK hArchB hKB hB_comp.measure_lt_top.ne).congr fun k ↦
    (momentPrimalVolumeOptValue_eq_sosDualVolumeOptValue hB_comp hKB hK_int k).symm

end FixedDegreeStrongDuality

end MvPolynomial
