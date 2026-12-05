module

public import PaperLib.Dynamics.Hyperbolic.DominatedSplitting.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Dominated Splitting for Continuous Matrix Cocycles over Compact Spaces

This module develops the theory of dominated splitting for continuous $2 \times 2$ complex matrix
cocycles $(T, B)$ over a topological dynamical system $(\Omega, T)$, where $T : \Omega \simeq_t
\Omega$ is a homeomorphism and $B \in C(\Omega, \mathrm{M}(2, \mathbb{C}))$ is a continuous matrix
map, building on `PaperLib.Dynamics.Hyperbolic.DominatedSplitting.Basic`. All results are proved
under standard Lean axioms.

## Main declarations

- **Dynamical cocycle products and dominated splitting**:
  `PaperLib.DominatedSplitting.dynCocycleProd`,
  `PaperLib.DominatedSplitting.dynCocycleProd_eq_seqCocycleProd`,
  `PaperLib.DominatedSplitting.dynCocycleProd_add`,
  `PaperLib.DominatedSplitting.det_dynCocycleProd`,
  `PaperLib.DominatedSplitting.continuous_dynCocycleProd`,
  `PaperLib.DominatedSplitting.IsDynSubspaceInvariant`,
  `PaperLib.DominatedSplitting.IsDynDominatedSplittingFor`,
  `PaperLib.DominatedSplitting.HasDynDominatedSplitting`,
  `PaperLib.DominatedSplitting.exists_pos_le_iff_pos_iInf_univ`,
  `PaperLib.DominatedSplitting.exists_pos_lt_iff_pos_iInf_chordalDist`.
- **Uniform orbit consequences and structural properties**:
  `PaperLib.DominatedSplitting.IsDynDominatedSplittingFor.apply_unstable_ne_zero`,
  `PaperLib.DominatedSplitting.IsDynDominatedSplittingFor.map_unstable_eq`,
  `PaperLib.DominatedSplitting.IsDynDominatedSplittingFor.exists_pos_norm_dynCocycleProd`,
  `PaperLib.DominatedSplitting.IsDynDominatedSplittingFor.exists_pos_chordalDist`,
  `PaperLib.DominatedSplitting.IsDynDominatedSplittingFor.orbit_isSeqDominatedSplittingFor`,
  `PaperLib.DominatedSplitting.IsDynDominatedSplittingFor.orbit_hasSeqDominatedSplitting`,
  `PaperLib.DominatedSplitting.HasDynDominatedSplitting.orbit_hasSeqDominatedSplitting`,
  `PaperLib.DominatedSplitting.IsDynDominatedSplittingFor.unique_directions`,
  `PaperLib.DominatedSplitting.hasDynDominatedSplitting_iff_lambda_two`.
- **Continuity from uniform separation and orbit-to-cocycle lifting**:
  `PaperLib.DominatedSplitting.continuous_directions_of_uniform_separation`,
  `PaperLib.DominatedSplitting.isDynDominatedSplittingFor_of_uniform_separation`,
  `PaperLib.DominatedSplitting.hasDynDominatedSplitting_iff_uniform_separation`,
  `PaperLib.DominatedSplitting.hasDynDominatedSplitting_of_uniform_orbits`.
- **Non-vacuity and negative witnesses**:
  `PaperLib.DominatedSplitting.hasDynDominatedSplitting_const_diagonal_two_one`,
  `PaperLib.DominatedSplitting.not_hasDynDominatedSplitting_const_one`,
  `PaperLib.DominatedSplitting.hasDynDominatedSplitting_sphere_const_diagonal_two_one`,
  `PaperLib.DominatedSplitting.not_hasDynDominatedSplitting_sphere_const_one`.

## References

- J. Bochi and N. Gourmelon, *Some characterizations of domination*, Mathematische Zeitschrift
  (2009), `doi:10.1007/s00209-009-0494-y`.
- A. Avila, J. Bochi, and J.-C. Yoccoz, *Uniformly hyperbolic finite-valued SL(2, R)-cocycles*,
  Commentarii Mathematici Helvetici (2010), `doi:10.4171/cmh/212`.
- E. R. Pujals and M. Sambarino, *On the dynamics of dominated splitting*, Annals of Mathematics
  (2009), `doi:10.4007/annals.2009.169.675`.
- C. Bonatti, L. J. Díaz, and M. Viana, *Dynamics Beyond Uniform Hyperbolicity*,
  Springer-Verlag, Berlin, 2005, `doi:10.1007/b138174`.
- M. Viana, *Lectures on Lyapunov Exponents*, Cambridge University Press, 2014,
  `doi:10.1017/cbo9781139976602`.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, `doi:10.1017/cbo9780511809187`.
-/

public section

open Filter Topology
open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.L2Operator

namespace PaperLib.DominatedSplitting

local notation "Vec2ℂ" => EuclideanSpace ℂ (Fin 2)
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "CP1" => ℙ ℂ (EuclideanSpace ℂ (Fin 2))
local notation "op2" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

/-! ### Private geometric and topological helpers -/

private noncomputable def unitVec (p : CP1) : Vec2ℂ := ((‖p.rep‖ : ℂ)⁻¹) • p.rep

private lemma unitVec_norm (p : CP1) : ‖unitVec p‖ = 1 := by
  simp [unitVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.rep_ne_zero)]

private lemma unitVec_ne_zero (p : CP1) : unitVec p ≠ 0 := fun h ↦ by
  have := unitVec_norm p; simp [h] at this

private lemma unitVec_mem (p : CP1) : unitVec p ∈ p.submodule := by
  rw [Projectivization.submodule_eq]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private lemma mk_eq_of_mem_submodule {p : CP1} {v : Vec2ℂ} (hv_mem : v ∈ p.submodule)
    (hv : v ≠ 0) : Projectivization.mk ℂ v hv = p := by
  apply Projectivization.submodule_injective; rw [Projectivization.submodule_mk]
  exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem)
    (by rw [finrank_span_singleton hv, p.finrank_submodule])

private lemma two_mul_norm_detCols_unitVec (p q : CP1) :
    2 * ‖detCols (unitVec p) (unitVec q)‖ = chordalDist p q := by
  conv_rhs => rw [← mk_eq_of_mem_submodule (unitVec_mem p) (unitVec_ne_zero p),
    ← mk_eq_of_mem_submodule (unitVec_mem q) (unitVec_ne_zero q)]
  rw [chordalDist_mk, unitVec_norm, unitVec_norm, mul_one, div_one]

private lemma exists_pow_gt_of_one_lt {lam : ℝ} (hlam : 1 < lam) (a : ℝ) :
    ∃ k : ℕ, a < lam ^ k := by
  have hd : 0 < lam - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (a / (lam - 1))
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (lam - 1) ≤ lam ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.cast_succ]; nlinarith [mul_nonneg (Nat.cast_nonneg n) hd.le]
  exact ⟨k, lt_of_lt_of_le (by linarith [(div_lt_iff₀ hd).mp hk]) (hbern k)⟩

private lemma chordalDist_le_of_domination {u s : Vec2ℂ} {a b : ℂ} {α β Λ : ℝ}
    (hα : 0 < α) (hαa : α ≤ ‖a‖) (hbβ : ‖b‖ ≤ β) (hΛ : 0 < Λ) (hβΛ : β / Λ ≤ α / 2)
    (hdom : Λ * ‖s‖ < ‖u‖) (hu : u ≠ 0) (hv : a • u + b • s ≠ 0) :
    chordalDist (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ (a • u + b • s) hv) ≤
      4 * β / (α * Λ) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hβ : 0 ≤ β := (norm_nonneg b).trans hbβ
  have hs_lt : ‖s‖ < ‖u‖ / Λ := (lt_div_iff₀ hΛ).mpr (by linarith)
  have hsub : ‖a‖ * ‖u‖ - ‖b‖ * ‖s‖ ≤ ‖a • u + b • s‖ := by
    simpa only [sub_neg_eq_add, norm_neg, norm_smul] using norm_sub_norm_le (a • u) (-(b • s))
  have hb_term : ‖b‖ * ‖s‖ ≤ (α / 2) * ‖u‖ := calc
    ‖b‖ * ‖s‖ ≤ β * (‖u‖ / Λ) := mul_le_mul hbβ hs_lt.le (norm_nonneg _) hβ
    _ = (β / Λ) * ‖u‖ := by ring
    _ ≤ (α / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hβΛ hu_pos.le
  have hv_ge : (α / 2) * ‖u‖ ≤ ‖a • u + b • s‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hαa hu_pos.le]
  rw [chordalDist_mk, detCols_add_right, detCols_smul_right, detCols_smul_right, detCols_self,
    mul_zero, zero_add, norm_mul]
  have hnum : 2 * (‖b‖ * ‖detCols u s‖) ≤ 2 * β * (‖u‖ * (‖u‖ / Λ)) := by
    have h1 := mul_le_mul hbβ ((norm_detCols_le u s).trans
      (mul_le_mul_of_nonneg_left hs_lt.le hu_pos.le)) (norm_nonneg _) hβ
    linarith
  have hden : (α / 2) * ‖u‖ ^ 2 ≤ ‖u‖ * ‖a • u + b • s‖ := by
    rw [sq]; nlinarith [mul_le_mul_of_nonneg_left hv_ge hu_pos.le]
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
    (by field_simp [hα.ne', hu_pos.ne', hΛ.ne']; ring)

private lemma homeomorph_zpow_succ_apply {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω)
    (j : ℤ) (ω : Ω) : (T ^ (j + 1)) ω = T ((T ^ j) ω) := by
  rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]

private lemma homeomorph_pow_apply_zpow {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω)
    (n : ℕ) (j : ℤ) (ω : Ω) : (T ^ n) ((T ^ j) ω) = (T ^ (j + n)) ω := by
  rw [← zpow_natCast, ← Homeomorph.mul_apply, ← zpow_add, add_comm]

private lemma homeomorph_pow_apply_neg_zpow {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω)
    (r : ℕ) (ω : Ω) : (T ^ r) ((T ^ (-(r : ℤ))) ω) = ω := by
  rw [homeomorph_pow_apply_zpow, neg_add_cancel, zpow_zero, Homeomorph.one_apply]

private lemma tendsto_op2 {X : Type*} {l : Filter X} {f : X → Mat2ℂ} {g : X → Vec2ℂ}
    {A : Mat2ℂ} {v : Vec2ℂ} (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun x ↦ op2 (f x) (g x)) l (𝓝 (op2 A v)) := by
  have heq : ∀ (M : Mat2ℂ) (w : Vec2ℂ),
      op2 M w = WithLp.toLp 2 (fun i : Fin 2 ↦ M i 0 * w 0 + M i 1 * w 1) := fun M w ↦ by
    ext i; rw [Matrix.toEuclideanCLM_apply_apply]; simp [Fin.sum_univ_two]
  simp only [heq]
  have hA : ∀ i j : Fin 2, Tendsto (fun x ↦ f x i j) l (𝓝 (A i j)) := fun i j ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) j
  have hv : ∀ j : Fin 2, Tendsto (fun x ↦ g x j) l (𝓝 (v j)) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) j).continuousAt.tendsto.comp hg
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ ((hA i 0).mul (hv 0)).add ((hA i 1).mul (hv 1)))

private lemma tendsto_nhds_unique_projCP1 {X : Type*} {l : Filter X} [l.NeBot]
    {f : X → CP1} {p q : CP1} (hp : Tendsto f l (𝓝 p)) (hq : Tendsto f l (𝓝 q)) : p = q :=
  stereoSphere_injective (tendsto_nhds_unique
    (continuous_stereoSphere.continuousAt.tendsto.comp hp)
    (continuous_stereoSphere.continuousAt.tendsto.comp hq))

private lemma tendsto_proj_of_tendsto_vec {X : Type*} {l : Filter X} {E : X → CP1}
    {v : X → Vec2ℂ} {v₀ : Vec2ℂ} (hv₀ : v₀ ≠ 0) (htend : Tendsto v l (𝓝 v₀))
    (hmem : ∀ x, v x ∈ (E x).submodule) :
    Tendsto E l (𝓝 (Projectivization.mk ℂ v₀ hv₀)) := by
  classical
  have hev : ∀ᶠ x in l, v x ≠ 0 := htend.eventually (isOpen_ne.mem_nhds hv₀)
  let u : X → {w : Vec2ℂ // w ≠ 0} := fun x ↦ if hx : v x ≠ 0 then ⟨v x, hx⟩ else ⟨v₀, hv₀⟩
  have hu_val : v =ᶠ[l] fun x ↦ (u x).1 := hev.mono fun x hx ↦ by simp [u, hx]
  have hu_tend : Tendsto u l (𝓝 ⟨v₀, hv₀⟩) := tendsto_subtype_rng.mpr (htend.congr' hu_val)
  have hcont : Continuous (fun w : {w : Vec2ℂ // w ≠ 0} ↦ Projectivization.mk ℂ w.1 w.2) :=
    Projectivization.continuous_mk continuous_subtype_val fun w ↦ w.2
  refine (hcont.continuousAt.tendsto.comp hu_tend).congr' (hev.mono fun x hx ↦ ?_)
  dsimp only [Function.comp_apply]
  have hu_eq : u x = ⟨v x, hx⟩ := by simp [u, hx]
  rw [hu_eq]; exact mk_eq_of_mem_submodule (hmem x) hx

private lemma exists_ultrafilter_tendsto_unit {X : Type*} (𝒰 : Ultrafilter X)
    {v : X → Vec2ℂ} (hv : ∀ x, ‖v x‖ = 1) :
    ∃ v₀ : Vec2ℂ, ‖v₀‖ = 1 ∧ Tendsto v (𝒰 : Filter X) (𝓝 v₀) := by
  have hmem : Metric.sphere (0 : Vec2ℂ) 1 ∈ 𝒰.map v :=
    Ultrafilter.mem_map.mpr (Filter.univ_mem' fun x ↦ mem_sphere_zero_iff_norm.mpr (hv x))
  obtain ⟨v₀, hv₀_mem, hv₀_le⟩ :=
    (isCompact_sphere (0 : Vec2ℂ) 1).ultrafilter_le_nhds' (𝒰.map v) hmem
  rw [Ultrafilter.coe_map] at hv₀_le
  exact ⟨v₀, mem_sphere_zero_iff_norm.mp hv₀_mem, hv₀_le⟩

/-! ### Section 1: Dynamical cocycle iterates and dominated splitting -/
section TopologicalSpace
variable {Ω : Type*} [TopologicalSpace Ω]

/-- Forward dynamical cocycle product $B_n(\omega) = B(T^{n - 1}\omega) \cdots B(\omega)$ with
$B_0(\omega) = I_2$. -/
def dynCocycleProd (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) : ℕ → Ω → Mat2ℂ
  | 0, _ => 1
  | n + 1, ω => B ((T ^ n) ω) * dynCocycleProd T B n ω

/-- Recursive characterization of `dynCocycleProd`. -/
lemma dynCocycleProd_def (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (n : ℕ) :
    dynCocycleProd T B n = Nat.rec (motive := fun _ ↦ Ω → Mat2ℂ) (fun _ ↦ 1)
      (fun k ih ω ↦ B ((T ^ k) ω) * ih ω) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun ω ↦ congrArg (B ((T ^ n) ω) * ·) (congrFun ih ω)

@[simp, grind =] lemma dynCocycleProd_zero (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (ω : Ω) :
    dynCocycleProd T B 0 ω = 1 := by rfl

@[simp, grind =] lemma dynCocycleProd_succ (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (n : ℕ) (ω : Ω) :
    dynCocycleProd T B (n + 1) ω = B ((T ^ n) ω) * dynCocycleProd T B n ω := by rfl

@[grind =] lemma dynCocycleProd_one (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (ω : Ω) :
    dynCocycleProd T B 1 ω = B ω := by simp [dynCocycleProd_succ, dynCocycleProd_zero]

/-- Bridge between dynamical cocycle products and sequence cocycle products along the orbit
$k \mapsto (T^k)\omega$. -/
@[simp, grind =]
theorem dynCocycleProd_eq_seqCocycleProd (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (n : ℕ) (j : ℤ)
    (ω : Ω) :
    dynCocycleProd T B n ((T ^ j) ω) = seqCocycleProd (fun k : ℤ ↦ B ((T ^ k) ω)) n j := by
  induction n with
  | zero => rw [dynCocycleProd_zero, seqCocycleProd_zero]
  | succ n ih => rw [dynCocycleProd_succ, seqCocycleProd_succ, ih, homeomorph_pow_apply_zpow]

/-- Specialization of `dynCocycleProd_eq_seqCocycleProd` at $j = 0$. -/
theorem dynCocycleProd_eq_seqCocycleProd_zero (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (n : ℕ) (ω : Ω) :
    dynCocycleProd T B n ω = seqCocycleProd (fun k : ℤ ↦ B ((T ^ k) ω)) n 0 := by
  simpa using dynCocycleProd_eq_seqCocycleProd T B n 0 ω

/-- Multiplicative cocycle law $B_{m+n}(\omega) = B_m(T^n\omega)\,B_n(\omega)$. -/
theorem dynCocycleProd_add (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (m n : ℕ) (ω : Ω) :
    dynCocycleProd T B (m + n) ω =
      dynCocycleProd T B m ((T ^ n) ω) * dynCocycleProd T B n ω := by
  rw [dynCocycleProd_eq_seqCocycleProd_zero, seqCocycleProd_add, zero_add,
    ← zpow_natCast, dynCocycleProd_eq_seqCocycleProd, dynCocycleProd_eq_seqCocycleProd_zero]

/-- Determinant formula $\det B_n(\omega) = \prod_{k=0}^{n-1} \det B(T^k\omega)$. -/
theorem det_dynCocycleProd (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (n : ℕ) (ω : Ω) :
    (dynCocycleProd T B n ω).det = ∏ k ∈ Finset.range n, (B ((T ^ k) ω)).det := by
  rw [dynCocycleProd_eq_seqCocycleProd_zero, det_seqCocycleProd]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [zero_add, zpow_natCast]

/-- For every $n \in \mathbb{N}$, the cocycle iterate $\omega \mapsto B_n(\omega)$ is continuous. -/
theorem continuous_dynCocycleProd (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (n : ℕ) :
    Continuous (dynCocycleProd T B n) := by
  induction n with | zero => exact continuous_const | succ n ih =>
    exact (B.continuous.comp (T ^ n).continuous).mul ih

/-- A line field $E : \Omega \to \mathbb{C}\mathbb{P}^1$ is $(T, B)$-invariant if
$B(\omega)[E(\omega)] \subseteq E(T\omega)$ for every $\omega \in \Omega$. -/
def IsDynSubspaceInvariant (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (E : Ω → CP1) : Prop :=
  ∀ ω : Ω, (E ω).submodule.map (op2 (B ω)).toLinearMap ≤ (E (T ω)).submodule

lemma isDynSubspaceInvariant_def (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (E : Ω → CP1) :
    IsDynSubspaceInvariant T B E =
      (∀ ω : Ω, (E ω).submodule.map (op2 (B ω)).toLinearMap ≤ (E (T ω)).submodule) := by rfl

@[grind =] lemma isDynSubspaceInvariant_iff {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)} {E : Ω → CP1} :
    IsDynSubspaceInvariant T B E ↔
      ∀ ω : Ω, (E ω).submodule.map (op2 (B ω)).toLinearMap ≤ (E (T ω)).submodule := Iff.rfl

/-- Restricting a $(T, B)$-invariant line field along any orbit $j \mapsto (T^j)\omega$ yields a
sequence-invariant line family. -/
theorem IsDynSubspaceInvariant.orbit_isSubspaceInvariant {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {E : Ω → CP1} (hE : IsDynSubspaceInvariant T B E) (ω : Ω) :
    IsSubspaceInvariant (fun j : ℤ ↦ B ((T ^ j) ω)) (fun j : ℤ ↦ E ((T ^ j) ω)) := by
  rw [isSubspaceInvariant_iff]; intro j; rw [homeomorph_zpow_succ_apply]; exact hE ((T ^ j) ω)

/-- Iterated dynamical invariance $B_n(\omega)[E(\omega)] \subseteq E(T^n\omega)$ for all
$n \in \mathbb{N}$ and $\omega \in \Omega$. -/
theorem IsDynSubspaceInvariant.map_dynCocycleProd {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)} {E : Ω → CP1}
    (hE : IsDynSubspaceInvariant T B E) (n : ℕ) (ω : Ω) :
    (E ω).submodule.map (op2 (dynCocycleProd T B n ω)).toLinearMap ≤
      (E ((T ^ n) ω)).submodule := by
  simpa [← dynCocycleProd_eq_seqCocycleProd_zero, zpow_natCast] using
    (hE.orbit_isSubspaceInvariant ω).map_seqCocycleProd n 0

private lemma IsDynSubspaceInvariant.apply_mem {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)} {E : Ω → CP1}
    (hE : IsDynSubspaceInvariant T B E) (n : ℕ) {ω : Ω} {v : Vec2ℂ} (hv : v ∈ (E ω).submodule) :
    op2 (dynCocycleProd T B n ω) v ∈ (E ((T ^ n) ω)).submodule :=
  hE.map_dynCocycleProd n ω (Submodule.mem_map_of_mem hv)

/-- Explicit dominated-splitting certificate for a continuous matrix cocycle $(T, B)$ with
continuous $(T, B)$-invariant unstable and stable line fields $E^u, E^s : \Omega \to
\mathbb{C}\mathbb{P}^1$, step $N > 0$, and domination factor $\lambda > 1$. -/
def IsDynDominatedSplittingFor (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (Eu Es : Ω → CP1)
    (N : ℕ) (lam : ℝ) : Prop :=
  (Continuous Eu ∧ Continuous Es) ∧
    (IsDynSubspaceInvariant T B Eu ∧ IsDynSubspaceInvariant T B Es) ∧
    (0 < N ∧ 1 < lam ∧ ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 →
      s ∈ (Es ω).submodule → ‖s‖ = 1 →
      lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖)

lemma isDynDominatedSplittingFor_def (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) (Eu Es : Ω → CP1)
    (N : ℕ) (lam : ℝ) :
    IsDynDominatedSplittingFor T B Eu Es N lam =
      ((Continuous Eu ∧ Continuous Es) ∧
        (IsDynSubspaceInvariant T B Eu ∧ IsDynSubspaceInvariant T B Es) ∧
        (0 < N ∧ 1 < lam ∧ ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 →
          s ∈ (Es ω).submodule → ‖s‖ = 1 →
          lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖)) := by rfl

@[grind =] lemma isDynDominatedSplittingFor_iff {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ} :
    IsDynDominatedSplittingFor T B Eu Es N lam ↔
      (Continuous Eu ∧ Continuous Es) ∧
        (IsDynSubspaceInvariant T B Eu ∧ IsDynSubspaceInvariant T B Es) ∧
        (0 < N ∧ 1 < lam ∧ ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 →
          s ∈ (Es ω).submodule → ‖s‖ = 1 →
          lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖) := Iff.rfl

/-- A continuous matrix cocycle $(T, B)$ over $\Omega$ admits a dominated splitting if there exist
continuous $(T, B)$-invariant unstable and stable line fields $E^u, E^s$, a positive step $N$, and
a domination factor $\lambda > 1$ satisfying `IsDynDominatedSplittingFor`. -/
def HasDynDominatedSplitting (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) : Prop :=
  ∃ Eu Es N lam, IsDynDominatedSplittingFor T B Eu Es N lam

lemma hasDynDominatedSplitting_def (T : Ω ≃ₜ Ω) (B : C(Ω, Mat2ℂ)) :
    HasDynDominatedSplitting T B = ∃ Eu Es N lam, IsDynDominatedSplittingFor T B Eu Es N lam := by
  rfl

@[grind =] lemma hasDynDominatedSplitting_iff {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)} :
    HasDynDominatedSplitting T B ↔
      ∃ Eu Es N lam, IsDynDominatedSplittingFor T B Eu Es N lam := Iff.rfl

end TopologicalSpace

section InfEquivalences

/-- Over a nonempty type $\Omega$, a uniform positive lower bound on a nonnegative function
$f : \Omega \to \mathbb{R}$ is equivalent to strict positivity of $\inf_{\omega \in \Omega}
f(\omega)$. -/
theorem exists_pos_le_iff_pos_iInf_univ {Ω : Type*} [Nonempty Ω] {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) : (∃ c > 0, ∀ ω : Ω, c ≤ f ω) ↔ 0 < ⨅ ω : Ω, f ω := by
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨ω, rfl⟩; exact hf ω⟩
  exact ⟨fun ⟨c, hc, hle⟩ ↦ hc.trans_le (le_ciInf hle),
    fun hpos ↦ ⟨⨅ ω : Ω, f ω, hpos, fun ω ↦ ciInf_le hbdd ω⟩⟩

/-- Over a nonempty type $\Omega$, uniform strict chordal separation
$\exists \delta > 0,\ \forall \omega,\ \delta < d(E^u(\omega), E^s(\omega))$ is equivalent to
$\inf_{\omega \in \Omega} d(E^u(\omega), E^s(\omega)) > 0$. -/
theorem exists_pos_lt_iff_pos_iInf_chordalDist {Ω : Type*} [Nonempty Ω] {Eu Es : Ω → CP1} :
    (∃ δ > 0, ∀ ω : Ω, δ < chordalDist (Eu ω) (Es ω)) ↔
      0 < ⨅ ω : Ω, chordalDist (Eu ω) (Es ω) := by
  have hbdd : BddBelow (Set.range fun ω ↦ chordalDist (Eu ω) (Es ω)) :=
    ⟨0, by rintro _ ⟨ω, rfl⟩; exact chordalDist_nonneg _ _⟩
  refine ⟨fun ⟨δ, hδ, hlt⟩ ↦ hδ.trans_le (le_ciInf fun ω ↦ (hlt ω).le), fun hpos ↦ ?_⟩
  exact ⟨(⨅ ω : Ω, chordalDist (Eu ω) (Es ω)) / 2, half_pos hpos,
    fun ω ↦ (half_lt_self hpos).trans_le (ciInf_le hbdd ω)⟩

end InfEquivalences

/-! ### Section 2: Uniform orbit consequences of dynamical dominated splitting -/
section PointwiseConsequences
variable {Ω : Type*} [TopologicalSpace Ω]

private lemma chordalDist_pos_of_domination {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)} {Eu Es : Ω → CP1}
    {N : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hdom : ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 →
      s ∈ (Es ω).submodule → ‖s‖ = 1 →
      lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖)
    (ω : Ω) : 0 < chordalDist (Eu ω) (Es ω) := by
  refine lt_of_le_of_ne (chordalDist_nonneg _ _) fun h0 ↦ ?_
  have heq : Eu ω = Es ω := (chordalDist_eq_zero_iff _ _).mp h0.symm
  have h := hdom ω (unitVec (Eu ω)) (unitVec (Eu ω)) (unitVec_mem _) (unitVec_norm _)
    (heq ▸ unitVec_mem _) (unitVec_norm _)
  nlinarith [norm_nonneg (op2 (dynCocycleProd T B N ω) (unitVec (Eu ω)))]

private lemma apply_cocycle_one_unstable_ne_zero {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ} (hN : 0 < N) (hlam : 1 < lam)
    (hdom : ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 →
      s ∈ (Es ω).submodule → ‖s‖ = 1 →
      lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖)
    (ω : Ω) {u : Vec2ℂ} (hu_mem : u ∈ (Eu ω).submodule) (hu0 : u ≠ 0) :
    op2 (B ω) u ≠ 0 := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let u₁ : Vec2ℂ := ((‖u‖ : ℂ)⁻¹) • u
  have hu₁_norm : ‖u₁‖ = 1 := by
    dsimp only [u₁]; rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hu_pos.le, inv_mul_cancel₀ hu_pos.ne']
  have hlt := hdom ω u₁ (unitVec (Es ω)) (Submodule.smul_mem _ _ hu_mem) hu₁_norm
    (unitVec_mem _) (unitVec_norm _)
  have hpos : 0 < ‖op2 (dynCocycleProd T B N ω) u₁‖ :=
    lt_of_le_of_lt (mul_nonneg (by linarith) (norm_nonneg _)) hlt
  intro h0
  have hsplit : dynCocycleProd T B N ω = dynCocycleProd T B (N - 1) (T ω) * B ω := by
    have h1 := dynCocycleProd_add T B (N - 1) 1 ω
    rwa [Nat.sub_add_cancel hN, dynCocycleProd_one, pow_one] at h1
  have hu₁0 : op2 (dynCocycleProd T B N ω) u₁ = 0 := by
    dsimp only [u₁]; rw [hsplit, map_mul, mul_apply_eq_comp, map_smul, h0, smul_zero, map_zero]
  rw [hu₁0, norm_zero] at hpos; exact lt_irrefl 0 hpos

private lemma apply_dynCocycleProd_unstable_ne_zero {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ} (hinv_u : IsDynSubspaceInvariant T B Eu)
    (hN : 0 < N) (hlam : 1 < lam)
    (hdom : ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 →
      s ∈ (Es ω).submodule → ‖s‖ = 1 →
      lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖)
    {n : ℕ} (hn : 0 < n) (ω : Ω) {u : Vec2ℂ} (hu_mem : u ∈ (Eu ω).submodule) (hu0 : u ≠ 0) :
    op2 (dynCocycleProd T B n ω) u ≠ 0 := by
  induction n, Nat.succ_le_of_lt hn using Nat.le_induction with
  | base =>
    rw [dynCocycleProd_one]
    exact apply_cocycle_one_unstable_ne_zero hN hlam hdom ω hu_mem hu0
  | succ m hm ih =>
    rw [dynCocycleProd_succ, map_mul, mul_apply_eq_comp]
    exact apply_cocycle_one_unstable_ne_zero hN hlam hdom ((T ^ m) ω)
      (hinv_u.apply_mem m hu_mem) (ih hm)

private lemma orbit_isSeqDominatedSplittingFor_of_uniform_sep {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam δ c : ℝ} (hinv_u : IsDynSubspaceInvariant T B Eu)
    (hinv_s : IsDynSubspaceInvariant T B Es) (hN : 0 < N) (hlam : 1 < lam)
    (hdom : ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 →
      s ∈ (Es ω).submodule → ‖s‖ = 1 →
      lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖)
    (hδ : 0 < δ) (hsep : ∀ ω : Ω, δ < chordalDist (Eu ω) (Es ω))
    (hc : 0 < c) (hnorm : ∀ ω : Ω, c ≤ ‖dynCocycleProd T B N ω‖) (ω : Ω) :
    IsSeqDominatedSplittingFor (fun j : ℤ ↦ B ((T ^ j) ω)) (fun j : ℤ ↦ Eu ((T ^ j) ω))
      (fun j : ℤ ↦ Es ((T ^ j) ω)) N lam δ c := by
  rw [isSeqDominatedSplittingFor_iff]
  refine ⟨⟨hinv_u.orbit_isSubspaceInvariant ω, hinv_s.orbit_isSubspaceInvariant ω⟩,
    ⟨hN, hlam, fun j u s hu_m hu hs_m hs ↦ ?_⟩,
    ⟨hδ, fun j ↦ hsep ((T ^ j) ω)⟩, ⟨hc, fun j ↦ ?_⟩⟩
  · rw [← dynCocycleProd_eq_seqCocycleProd]; exact hdom ((T ^ j) ω) u s hu_m hu hs_m hs
  · rw [← dynCocycleProd_eq_seqCocycleProd]; exact hnorm ((T ^ j) ω)

/-- Under a dynamical dominated splitting, $B(\omega)$ never annihilates a nonzero vector in the
unstable line $E^u(\omega)$. -/
theorem IsDynDominatedSplittingFor.apply_unstable_ne_zero {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ} (h : IsDynDominatedSplittingFor T B Eu Es N lam)
    (ω : Ω) {u : Vec2ℂ} (hu_mem : u ∈ (Eu ω).submodule) (hu0 : u ≠ 0) :
    op2 (B ω) u ≠ 0 := by
  simpa [dynCocycleProd_one] using apply_dynCocycleProd_unstable_ne_zero h.2.1.1 h.2.2.1
    h.2.2.2.1 h.2.2.2.2 Nat.one_pos ω hu_mem hu0

/-- Under a dynamical dominated splitting, $B(\omega)$ maps $E^u(\omega)$ onto $E^u(T\omega)$ for
every $\omega \in \Omega$. -/
theorem IsDynDominatedSplittingFor.map_unstable_eq {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ} (h : IsDynDominatedSplittingFor T B Eu Es N lam)
    (ω : Ω) :
    (Eu ω).submodule.map (op2 (B ω)).toLinearMap = (Eu (T ω)).submodule := by
  refine Submodule.eq_of_le_of_finrank_eq (h.2.1.1 ω) ?_
  have hne := h.apply_unstable_ne_zero ω (unitVec_mem _) (unitVec_ne_zero _)
  have hle1 : 1 ≤ Module.finrank ℂ ((Eu ω).submodule.map (op2 (B ω)).toLinearMap) := by
    rw [← finrank_span_singleton (K := ℂ) hne]
    exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.mem_map_of_mem (unitVec_mem _)))
  have hle2 : Module.finrank ℂ ((Eu ω).submodule.map (op2 (B ω)).toLinearMap) ≤ 1 := by
    rw [← (Eu (T ω)).finrank_submodule]; exact Submodule.finrank_mono (h.2.1.1 ω)
  rw [(Eu (T ω)).finrank_submodule]; omega

end PointwiseConsequences

section CompactConsequences
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]

private lemma exists_upper_bound_cocycle (B : C(Ω, Mat2ℂ)) : ∃ M > 0, ∀ ω : Ω, ‖B ω‖ ≤ M := by
  by_cases hne : Nonempty Ω
  · obtain ⟨ω₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      B.continuous.norm.continuousOn
    exact ⟨max ‖B ω₀‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun ω ↦ (hmax (Set.mem_univ ω)).trans (le_max_left _ _)⟩
  · exact ⟨1, zero_lt_one, fun ω ↦ (hne ⟨ω⟩).elim⟩

private lemma exists_pos_norm_dynCocycleProd_of_domination {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ} (hinv_u : IsDynSubspaceInvariant T B Eu)
    (hN : 0 < N) (hlam : 1 < lam)
    (hdom : ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 → s ∈ (Es ω).submodule → ‖s‖ = 1 →
      lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖)
    {n : ℕ} (hn : 0 < n) : ∃ c > 0, ∀ ω : Ω, c ≤ ‖dynCocycleProd T B n ω‖ := by
  by_cases hne : Nonempty Ω
  · obtain ⟨ω₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_dynCocycleProd T B n).norm.continuousOn
    have hn_ne := apply_dynCocycleProd_unstable_ne_zero hinv_u hN hlam hdom hn ω₀
      (unitVec_mem _) (unitVec_ne_zero _)
    have hc_pos : 0 < ‖dynCocycleProd T B n ω₀‖ := (norm_pos_iff.mpr hn_ne).trans_le <| by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      simpa [unitVec_norm] using ContinuousLinearMap.le_opNorm
        (op2 (dynCocycleProd T B n ω₀)) (unitVec (Eu ω₀))
    exact ⟨‖dynCocycleProd T B n ω₀‖, hc_pos, fun ω ↦ hmin (Set.mem_univ ω)⟩
  · exact ⟨1, zero_lt_one, fun ω ↦ (hne ⟨ω⟩).elim⟩

/-- Over a compact base space $\Omega$, every positive cocycle iterate $B_n(\omega)$ ($n > 0$) of a
cocycle with dominated splitting satisfies a uniform positive norm lower bound. -/
theorem IsDynDominatedSplittingFor.exists_pos_norm_dynCocycleProd {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ} (h : IsDynDominatedSplittingFor T B Eu Es N lam)
    {n : ℕ} (hn : 0 < n) : ∃ c > 0, ∀ ω : Ω, c ≤ ‖dynCocycleProd T B n ω‖ :=
  exists_pos_norm_dynCocycleProd_of_domination h.2.1.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hn

/-- Over a compact base space $\Omega$, the unstable and stable line fields of a cocycle with
dominated splitting are uniformly chordally separated: $\exists \delta > 0,\ \forall \omega,\
\delta < d(E^u(\omega), E^s(\omega))$. -/
theorem IsDynDominatedSplittingFor.exists_pos_chordalDist {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ} (h : IsDynDominatedSplittingFor T B Eu Es N lam) :
    ∃ δ > 0, ∀ ω : Ω, δ < chordalDist (Eu ω) (Es ω) := by
  by_cases hne : Nonempty Ω
  · obtain ⟨ω₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_chordalDist.comp (h.1.1.prodMk h.1.2)).continuousOn
    have hpos := chordalDist_pos_of_domination h.2.2.2.1 h.2.2.2.2 ω₀
    exact ⟨chordalDist (Eu ω₀) (Es ω₀) / 2, half_pos hpos,
      fun ω ↦ (half_lt_self hpos).trans_le (hmin (Set.mem_univ ω))⟩
  · exact ⟨1, zero_lt_one, fun ω ↦ (hne ⟨ω⟩).elim⟩

/-- Over a compact base space $\Omega$, a dynamical dominated splitting induces sequence-level
dominated splittings along every orbit $j \mapsto B(T^j\omega)$ with parameters $(N, \lambda,
\delta, c)$ independent of $\omega \in \Omega$. -/
theorem IsDynDominatedSplittingFor.orbit_isSeqDominatedSplittingFor {T : Ω ≃ₜ Ω}
    {B : C(Ω, Mat2ℂ)} {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ}
    (h : IsDynDominatedSplittingFor T B Eu Es N lam) :
    ∃ δ > 0, ∃ c > 0, ∀ ω : Ω,
      IsSeqDominatedSplittingFor (fun j : ℤ ↦ B ((T ^ j) ω)) (fun j : ℤ ↦ Eu ((T ^ j) ω))
        (fun j : ℤ ↦ Es ((T ^ j) ω)) N lam δ c := by
  obtain ⟨δ, hδ, hsep⟩ := h.exists_pos_chordalDist
  obtain ⟨c, hc, hnorm⟩ := h.exists_pos_norm_dynCocycleProd h.2.2.1
  exact ⟨δ, hδ, c, hc, orbit_isSeqDominatedSplittingFor_of_uniform_sep
    h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hδ hsep hc hnorm⟩

/-- Every orbit of a cocycle satisfying `IsDynDominatedSplittingFor` over a compact space admits a
sequence-level dominated splitting. -/
theorem IsDynDominatedSplittingFor.orbit_hasSeqDominatedSplitting {T : Ω ≃ₜ Ω}
    {B : C(Ω, Mat2ℂ)} {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ}
    (h : IsDynDominatedSplittingFor T B Eu Es N lam) (ω : Ω) :
    HasSeqDominatedSplitting (fun j : ℤ ↦ B ((T ^ j) ω)) := by
  obtain ⟨M, -, hM⟩ := exists_upper_bound_cocycle B
  obtain ⟨δ, -, c, -, horb⟩ := h.orbit_isSeqDominatedSplittingFor
  exact hasSeqDominatedSplitting_iff.mpr ⟨⟨M, fun j ↦ hM ((T ^ j) ω)⟩, _, _, N, lam, δ, c, horb ω⟩

/-- Every orbit of a cocycle admitting a dynamical dominated splitting over a compact space admits
a sequence-level dominated splitting. -/
theorem HasDynDominatedSplitting.orbit_hasSeqDominatedSplitting {T : Ω ≃ₜ Ω}
    {B : C(Ω, Mat2ℂ)} (h : HasDynDominatedSplitting T B) (ω : Ω) :
    HasSeqDominatedSplitting (fun j : ℤ ↦ B ((T ^ j) ω)) := by
  rcases h with ⟨Eu, Es, N, lam, hds⟩; exact hds.orbit_hasSeqDominatedSplitting ω

/-- Uniqueness of the invariant unstable and stable line fields $E^u$ and $E^s$ for a dynamical
dominated splitting over a compact space. -/
theorem IsDynDominatedSplittingFor.unique_directions {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es Fu Fs : Ω → CP1} {N₁ N₂ : ℕ} {lam₁ lam₂ : ℝ}
    (h₁ : IsDynDominatedSplittingFor T B Eu Es N₁ lam₁)
    (h₂ : IsDynDominatedSplittingFor T B Fu Fs N₂ lam₂) : Eu = Fu ∧ Es = Fs := by
  obtain ⟨δ₁, -, c₁, -, horb₁⟩ := h₁.orbit_isSeqDominatedSplittingFor
  obtain ⟨δ₂, -, c₂, -, horb₂⟩ := h₂.orbit_isSeqDominatedSplittingFor
  exact ⟨funext fun ω ↦ by simpa using congrFun ((horb₁ ω).unique_directions (horb₂ ω)).1 0,
    funext fun ω ↦ by simpa using congrFun ((horb₁ ω).unique_directions (horb₂ ω)).2 0⟩

/-- Without loss of generality, the domination factor $\lambda$ in `HasDynDominatedSplitting` over
a compact space can be normalized to $\lambda = 2$. -/
theorem hasDynDominatedSplitting_iff_lambda_two {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)} :
    HasDynDominatedSplitting T B ↔ ∃ Eu Es N, IsDynDominatedSplittingFor T B Eu Es N 2 := by
  refine ⟨?_, fun ⟨Eu, Es, N, h⟩ ↦ ⟨Eu, Es, N, 2, h⟩⟩
  rintro ⟨Eu, Es, N, lam, hds⟩; obtain ⟨δ, -, c, -, horb⟩ := hds.orbit_isSeqDominatedSplittingFor
  obtain ⟨k, hk⟩ := exists_pow_gt_of_one_lt hds.2.2.2.1 2
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; norm_num at hk
  refine ⟨Eu, Es, k * N, hds.1, hds.2.1, Nat.mul_pos hk1 hds.2.2.1, by norm_num,
    fun ω u s hu_m hu hs_m hs ↦ ?_⟩
  obtain ⟨-, ⟨-, -, hd⟩, -, -⟩ := isSeqDominatedSplittingFor_iff.mp ((horb ω).domination_mul hk1)
  have hdom := hd 0 u s (by simpa using hu_m) hu (by simpa using hs_m) hs
  rw [← dynCocycleProd_eq_seqCocycleProd_zero] at hdom
  exact (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)).trans_lt hdom

end CompactConsequences

/-! ### Section 3: Continuity from uniform separation and orbit-to-cocycle lifting -/
section ContinuityHelpers
variable {Ω : Type*} [TopologicalSpace Ω]

private lemma continuous_stable_of_domination {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam δ : ℝ} (hlam : 1 < lam) (hδ : 0 < δ)
    (hsep : ∀ ω : Ω, δ < chordalDist (Eu ω) (Es ω))
    (horb_dom : ∀ (ω : Ω) {m : ℕ}, 1 ≤ m →
      lam ^ m * ‖op2 (dynCocycleProd T B (m * N) ω) (unitVec (Es ω))‖ <
        ‖op2 (dynCocycleProd T B (m * N) ω) (unitVec (Eu ω))‖) :
    Continuous Es := by
  rw [continuous_iff_ultrafilter]; intro ω₀ 𝒰 h𝒰
  obtain ⟨u_lim, -, hu_tend⟩ := exists_ultrafilter_tendsto_unit 𝒰 (v := fun ω ↦ unitVec (Eu ω))
    (fun ω ↦ unitVec_norm _)
  obtain ⟨s_lim, hs_lim_n, hs_tend⟩ := exists_ultrafilter_tendsto_unit 𝒰
    (v := fun ω ↦ unitVec (Es ω)) (fun ω ↦ unitVec_norm _)
  have hs_lim_ne : s_lim ≠ 0 := fun h0 ↦ by simp [h0] at hs_lim_n
  have hEs_tend : Tendsto Es (𝒰 : Filter Ω) (𝓝 (Projectivization.mk ℂ s_lim hs_lim_ne)) :=
    tendsto_proj_of_tendsto_vec hs_lim_ne hs_tend (fun ω ↦ unitVec_mem _)
  have hlim_dom : ∀ m ≥ 1,
      lam ^ m * ‖op2 (dynCocycleProd T B (m * N) ω₀) s_lim‖ ≤
        ‖op2 (dynCocycleProd T B (m * N) ω₀) u_lim‖ := fun m hm ↦ by
    have hB_tend := ((continuous_dynCocycleProd T B (m * N)).continuousAt.tendsto).mono_left h𝒰
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (tendsto_op2 hB_tend hs_tend).norm)
      (tendsto_op2 hB_tend hu_tend).norm
      (Filter.Eventually.of_forall fun ω ↦ (horb_dom ω hm).le)
  let u₀ : Vec2ℂ := unitVec (Eu ω₀); let s₀ : Vec2ℂ := unitVec (Es ω₀)
  have hdet_ne : detCols u₀ s₀ ≠ 0 := norm_pos_iff.mp <| by
    linarith [two_mul_norm_detCols_unitVec (Eu ω₀) (Es ω₀), hsep ω₀]
  set a := detCols s_lim s₀ / detCols u₀ s₀; set b := detCols u₀ s_lim / detCols u₀ s₀
  set c_u := detCols u_lim s₀ / detCols u₀ s₀; set d_u := detCols u₀ u_lim / detCols u₀ s₀
  have ha0 : a = 0 := by
    by_contra ha_ne; have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    obtain ⟨k, hk⟩ := exists_pow_gt_of_one_lt hlam ((‖b‖ + ‖c_u‖ + ‖d_u‖ + 1) / ‖a‖)
    let Tm := op2 (dynCocycleProd T B ((k + 1) * N) ω₀)
    have hdom0 : lam ^ (k + 1) * ‖Tm s₀‖ < ‖Tm u₀‖ := horb_dom ω₀ (Nat.succ_pos k)
    have hTu_pos : 0 < ‖Tm u₀‖ := lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hdom0
    have hTs_le : ‖Tm s₀‖ ≤ ‖Tm u₀‖ := by
      nlinarith [one_le_pow₀ hlam.le (n := k + 1), norm_nonneg (Tm s₀)]
    have hTs'_ge : ‖a‖ * ‖Tm u₀‖ - ‖b‖ * ‖Tm s₀‖ ≤ ‖Tm s_lim‖ := by
      have hlin : Tm s_lim = a • Tm u₀ + b • Tm s₀ := by
        conv_lhs => rw [cramer_expansion hdet_ne s_lim]; rw [map_add, map_smul, map_smul]
      rw [hlin]; simpa only [sub_neg_eq_add, norm_neg, norm_smul] using
        norm_sub_norm_le (a • Tm u₀) (-(b • Tm s₀))
    have hTu'_le : ‖Tm u_lim‖ ≤ ‖c_u‖ * ‖Tm u₀‖ + ‖d_u‖ * ‖Tm s₀‖ := by
      have hlin : Tm u_lim = c_u • Tm u₀ + d_u • Tm s₀ := by
        conv_lhs => rw [cramer_expansion hdet_ne u_lim]; rw [map_add, map_smul, map_smul]
      rw [hlin]; exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    have h1 : lam ^ (k + 1) * (‖a‖ * ‖Tm u₀‖ - ‖b‖ * ‖Tm s₀‖) ≤
        ‖c_u‖ * ‖Tm u₀‖ + ‖d_u‖ * ‖Tm s₀‖ :=
      (mul_le_mul_of_nonneg_left hTs'_ge (by positivity)).trans
        ((hlim_dom (k + 1) (Nat.succ_pos k)).trans hTu'_le)
    have h2 : lam ^ (k + 1) * ‖a‖ * ‖Tm u₀‖ ≤ (‖b‖ + ‖c_u‖ + ‖d_u‖) * ‖Tm u₀‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hdom0.le (norm_nonneg b),
        mul_le_mul_of_nonneg_left hTs_le (norm_nonneg d_u)]
    have h3 : lam ^ (k + 1) * ‖a‖ ≤ ‖b‖ + ‖c_u‖ + ‖d_u‖ := le_of_mul_le_mul_right h2 hTu_pos
    have h4 : (‖b‖ + ‖c_u‖ + ‖d_u‖ + 1) / ‖a‖ < lam ^ (k + 1) :=
      hk.trans_le (by rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < lam) k])
    linarith [(div_lt_iff₀ ha_pos).mp h4, hδ]
  have hFs_eq : Projectivization.mk ℂ s_lim hs_lim_ne = Es ω₀ := by
    rw [← chordalDist_eq_zero_iff, ← mk_eq_of_mem_submodule (unitVec_mem (Es ω₀))
      (unitVec_ne_zero _), chordalDist_mk, hs_lim_n, unitVec_norm, mul_one, div_one,
      (div_eq_zero_iff.mp ha0).resolve_right hdet_ne, norm_zero, mul_zero]
  rwa [hFs_eq] at hEs_tend

private lemma continuous_unstable_of_domination {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam δ c : ℝ} (hinv_u : IsDynSubspaceInvariant T B Eu)
    (hEs_cont : Continuous Es) (hlam : 1 < lam) (hδ : 0 < δ) (hc : 0 < c)
    (hsep : ∀ ω : Ω, δ < chordalDist (Eu ω) (Es ω))
    (horb_ge : ∀ (ω : Ω) {m : ℕ}, 1 ≤ m →
      (c * δ / 4) ^ m * δ / 4 ≤ ‖op2 (dynCocycleProd T B (m * N) ω) (unitVec (Eu ω))‖)
    (horb_dom : ∀ (ω : Ω) {m : ℕ}, 1 ≤ m →
      lam ^ m * ‖op2 (dynCocycleProd T B (m * N) ω) (unitVec (Es ω))‖ <
        ‖op2 (dynCocycleProd T B (m * N) ω) (unitVec (Eu ω))‖) :
    Continuous Eu := by
  rw [continuous_iff_ultrafilter]; intro ω₀ 𝒰 h𝒰
  obtain ⟨u_lim, hu_lim_n, hu_tend⟩ := exists_ultrafilter_tendsto_unit 𝒰
    (v := fun ω ↦ unitVec (Eu ω)) (fun ω ↦ unitVec_norm _)
  have hu_lim_ne : u_lim ≠ 0 := fun h0 ↦ by simp [h0] at hu_lim_n
  let Fu₀ : CP1 := Projectivization.mk ℂ u_lim hu_lim_ne
  have hEu_tend : Tendsto Eu (𝒰 : Filter Ω) (𝓝 Fu₀) :=
    tendsto_proj_of_tendsto_vec hu_lim_ne hu_tend (fun ω ↦ unitVec_mem _)
  suffices hFu_eq : Eu ω₀ = Fu₀ by rwa [← hFu_eq] at hEu_tend
  rw [← chordalDist_eq_zero_iff]; refine le_antisymm ?_ (chordalDist_nonneg _ _)
  by_contra hpos; push Not at hpos
  obtain ⟨k, hk⟩ := exists_pow_gt_of_one_lt hlam
    (max (8 / δ ^ 2) (16 / (δ ^ 2 * chordalDist (Eu ω₀) Fu₀)))
  let r : ℕ := (k + 1) * N; let S_inv : Ω ≃ₜ Ω := T ^ (-(r : ℤ)); let ω' : Ω := S_inv ω₀
  have hS_tend : Tendsto S_inv (𝒰 : Filter Ω) (𝓝 ω') :=
    (S_inv.continuous.continuousAt.tendsto).mono_left h𝒰
  obtain ⟨u_back, hu_back_n, hu_back_tend⟩ := exists_ultrafilter_tendsto_unit 𝒰
    (v := fun ω ↦ unitVec (Eu (S_inv ω))) (fun ω ↦ unitVec_norm _)
  have hu_back_ne : u_back ≠ 0 := fun h0 ↦ by simp [h0] at hu_back_n
  let G_u : CP1 := Projectivization.mk ℂ u_back hu_back_ne
  have hEu_back_tend : Tendsto (fun ω ↦ Eu (S_inv ω)) (𝒰 : Filter Ω) (𝓝 G_u) :=
    tendsto_proj_of_tendsto_vec hu_back_ne hu_back_tend (fun ω ↦ unitVec_mem _)
  have hsep_back : δ ≤ chordalDist G_u (Es ω') :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (continuous_chordalDist.continuousAt.tendsto.comp
        (hEu_back_tend.prodMk_nhds (hEs_cont.continuousAt.tendsto.comp hS_tend)))
      (Filter.Eventually.of_forall fun ω ↦ (hsep (S_inv ω)).le)
  let w_lim : Vec2ℂ := op2 (dynCocycleProd T B r ω') u_back
  have hw_tend : Tendsto (fun ω ↦ op2 (dynCocycleProd T B r (S_inv ω)) (unitVec (Eu (S_inv ω))))
      (𝒰 : Filter Ω) (𝓝 w_lim) :=
    tendsto_op2 ((continuous_dynCocycleProd T B r).continuousAt.tendsto.comp hS_tend) hu_back_tend
  have hw_ge : (c * δ / 4) ^ (k + 1) * δ / 4 ≤ ‖w_lim‖ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hw_tend.norm
      (Filter.Eventually.of_forall fun ω ↦ horb_ge (S_inv ω) (Nat.succ_pos k))
  have hw_ne : w_lim ≠ 0 := norm_pos_iff.mp
    ((by positivity : 0 < (c * δ / 4) ^ (k + 1) * δ / 4).trans_le hw_ge)
  have hEu_via_w : Tendsto Eu (𝒰 : Filter Ω) (𝓝 (Projectivization.mk ℂ w_lim hw_ne)) := by
    refine tendsto_proj_of_tendsto_vec hw_ne hw_tend fun ω ↦ ?_
    simpa only [S_inv, homeomorph_pow_apply_neg_zpow] using
      hinv_u.apply_mem r (unitVec_mem (Eu (S_inv ω)))
  have hFu_mk : Projectivization.mk ℂ w_lim hw_ne = Fu₀ :=
    tendsto_nhds_unique_projCP1 hEu_via_w hEu_tend
  let u' : Vec2ℂ := unitVec (Eu ω'); let s' : Vec2ℂ := unitVec (Es ω')
  have hdet_ne' : detCols u' s' ≠ 0 := norm_pos_iff.mp <| by
    linarith [two_mul_norm_detCols_unitVec (Eu ω') (Es ω'), hsep ω']
  set a := detCols u_back s' / detCols u' s'; set b := detCols u' u_back / detCols u' s'
  have ha_ge : δ / 2 ≤ ‖a‖ := by
    rw [norm_div]
    have hcd : chordalDist G_u (Es ω') = 2 * ‖detCols u_back s'‖ := by
      conv_lhs => rw [← mk_eq_of_mem_submodule (unitVec_mem (Es ω')) (unitVec_ne_zero _)]
      rw [chordalDist_mk, hu_back_n, unitVec_norm, mul_one, div_one]
    exact (by linarith : δ / 2 ≤ ‖detCols u_back s'‖ / 1).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hdet_ne')
        (by simpa [u', s', unitVec_norm] using norm_detCols_le u' s'))
  have hb_le : ‖b‖ ≤ 2 / δ := by
    rw [norm_div]
    have hden : δ / 2 < ‖detCols u' s'‖ := by
      linarith [two_mul_norm_detCols_unitVec (Eu ω') (Es ω'), hsep ω']
    exact (div_le_div₀ zero_le_one
      (by simpa [u', hu_back_n, unitVec_norm] using norm_detCols_le u' u_back)
      (by positivity) hden.le).trans_eq (by ring)
  let Tr := op2 (dynCocycleProd T B r ω')
  have hdom_r : lam ^ (k + 1) * ‖Tr s'‖ < ‖Tr u'‖ := horb_dom ω' (Nat.succ_pos k)
  have hTu'_ne : Tr u' ≠ 0 := norm_pos_iff.mp <|
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hdom_r
  have hw_exp : w_lim = a • Tr u' + b • Tr s' := by
    change Tr u_back = a • Tr u' + b • Tr s'
    conv_lhs => rw [cramer_expansion hdet_ne' u_back]; rw [map_add, map_smul, map_smul]
  have hEu₀_mk : Projectivization.mk ℂ (Tr u') hTu'_ne = Eu ω₀ :=
    mk_eq_of_mem_submodule (by
      simpa only [ω', S_inv, homeomorph_pow_apply_neg_zpow] using
        hinv_u.apply_mem r (unitVec_mem (Eu ω'))) hTu'_ne
  have hFu₀_exp : Projectivization.mk ℂ (a • Tr u' + b • Tr s') (hw_exp ▸ hw_ne) = Fu₀ := by
    simpa only [← hw_exp] using hFu_mk
  have hlam_gt : max (8 / δ ^ 2) (16 / (δ ^ 2 * chordalDist (Eu ω₀) Fu₀)) < lam ^ (k + 1) :=
    hk.trans_le (by rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < lam) k])
  have hlam_pos : 0 < lam ^ (k + 1) := pow_pos (by linarith) _
  have hβΛ : (2 / δ) / lam ^ (k + 1) ≤ (δ / 2) / 2 := by
    rw [div_le_iff₀ hlam_pos, div_le_iff₀ hδ]
    have hlt := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp ((le_max_left _ _).trans_lt hlam_gt)
    exact (by linarith [hlt] : (2 : ℝ) ≤ lam ^ (k + 1) * δ ^ 2 / 4).trans_eq (by ring)
  have hdist := chordalDist_le_of_domination (by positivity : 0 < δ / 2) ha_ge hb_le hlam_pos
    hβΛ hdom_r hTu'_ne (hw_exp ▸ hw_ne)
  rw [hEu₀_mk, hFu₀_exp] at hdist
  have hEq : 4 * (2 / δ) / (δ / 2 * lam ^ (k + 1)) = 16 / (δ ^ 2 * lam ^ (k + 1)) := by
    field_simp [hδ.ne', hlam_pos.ne']; ring
  have hcontra : 16 / (δ ^ 2 * lam ^ (k + 1)) < chordalDist (Eu ω₀) Fu₀ := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (mul_pos (sq_pos_of_pos hδ) hpos)).mp
      ((le_max_right _ _).trans_lt hlam_gt)
    linarith
  linarith

end ContinuityHelpers

section LiftingAndEquivalence
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]

/-- Over a compact topological space $\Omega$, if $(T, B)$-invariant line fields $E^u, E^s :
\Omega \to \mathbb{C}\mathbb{P}^1$ satisfy $(N, \lambda)$-domination and uniform chordal separation
$\inf_{\omega \in \Omega} d(E^u(\omega), E^s(\omega)) > 0$, then both $E^u$ and $E^s$ are
continuous on $\Omega$. -/
theorem continuous_directions_of_uniform_separation {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam δ : ℝ}
    (hinv_u : IsDynSubspaceInvariant T B Eu) (hinv_s : IsDynSubspaceInvariant T B Es)
    (hN : 0 < N) (hlam : 1 < lam)
    (hdom : ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 → s ∈ (Es ω).submodule → ‖s‖ = 1 →
      lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖)
    (hδ : 0 < δ) (hsep : ∀ ω : Ω, δ < chordalDist (Eu ω) (Es ω)) :
    Continuous Eu ∧ Continuous Es := by
  obtain ⟨c, hc, hnorm⟩ := exists_pos_norm_dynCocycleProd_of_domination hinv_u hN hlam hdom hN
  have horb := orbit_isSeqDominatedSplittingFor_of_uniform_sep
    hinv_u hinv_s hN hlam hdom hδ hsep hc hnorm
  have horb_ge : ∀ (ω : Ω) {m : ℕ}, 1 ≤ m →
      (c * δ / 4) ^ m * δ / 4 ≤ ‖op2 (dynCocycleProd T B (m * N) ω) (unitVec (Eu ω))‖ :=
    fun ω {m} hm ↦ by simpa [← dynCocycleProd_eq_seqCocycleProd_zero] using
      ((horb ω).domination_mul hm).norm_apply_unstable_ge 0 (unitVec_mem _) (unitVec_norm _)
  have horb_dom : ∀ (ω : Ω) {m : ℕ}, 1 ≤ m →
      lam ^ m * ‖op2 (dynCocycleProd T B (m * N) ω) (unitVec (Es ω))‖ <
        ‖op2 (dynCocycleProd T B (m * N) ω) (unitVec (Eu ω))‖ := fun ω {m} hm ↦ by
    obtain ⟨-, ⟨-, -, hd⟩, -, -⟩ := isSeqDominatedSplittingFor_iff.mp ((horb ω).domination_mul hm)
    simpa [← dynCocycleProd_eq_seqCocycleProd_zero] using
      hd 0 (unitVec (Eu ω)) (unitVec (Es ω)) (by simpa using unitVec_mem _) (unitVec_norm _)
        (by simpa using unitVec_mem _) (unitVec_norm _)
  have hEs_cont := continuous_stable_of_domination hlam hδ hsep horb_dom
  exact ⟨continuous_unstable_of_domination hinv_u hEs_cont hlam hδ hc hsep horb_ge horb_dom,
    hEs_cont⟩

/-- Over a compact space $\Omega$, invariant line fields satisfying $(N, \lambda)$-domination and
uniform chordal separation automatically satisfy `IsDynDominatedSplittingFor`. -/
theorem isDynDominatedSplittingFor_of_uniform_separation {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {Eu Es : Ω → CP1} {N : ℕ} {lam δ : ℝ}
    (hinv_u : IsDynSubspaceInvariant T B Eu) (hinv_s : IsDynSubspaceInvariant T B Es)
    (hN : 0 < N) (hlam : 1 < lam)
    (hdom : ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 → s ∈ (Es ω).submodule → ‖s‖ = 1 →
      lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖)
    (hδ : 0 < δ) (hsep : ∀ ω : Ω, δ < chordalDist (Eu ω) (Es ω)) :
    IsDynDominatedSplittingFor T B Eu Es N lam :=
  ⟨continuous_directions_of_uniform_separation hinv_u hinv_s hN hlam hdom hδ hsep,
    ⟨hinv_u, hinv_s⟩, hN, hlam, hdom⟩

/-- Equivalence between continuity of the invariant line fields and uniform chordal separation in
the definition of `HasDynDominatedSplitting` over a compact space $\Omega$. -/
theorem hasDynDominatedSplitting_iff_uniform_separation {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)} :
    HasDynDominatedSplitting T B ↔
      ∃ Eu Es N lam δ, 0 < δ ∧ (∀ ω, δ < chordalDist (Eu ω) (Es ω)) ∧
        IsDynSubspaceInvariant T B Eu ∧ IsDynSubspaceInvariant T B Es ∧ 0 < N ∧ 1 < lam ∧
        ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 → s ∈ (Es ω).submodule → ‖s‖ = 1 →
          lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖ := by
  refine ⟨fun ⟨Eu, Es, N, lam, hds⟩ ↦ ?_,
    fun ⟨Eu, Es, N, lam, δ, hδ, hsep, hinv_u, hinv_s, hN, hlam, hdom⟩ ↦
      ⟨Eu, Es, N, lam,
        isDynDominatedSplittingFor_of_uniform_separation hinv_u hinv_s hN hlam hdom hδ hsep⟩⟩
  obtain ⟨δ, hδ, hsep⟩ := hds.exists_pos_chordalDist
  exact ⟨Eu, Es, N, lam, δ, hδ, hsep, hds.2.1.1, hds.2.1.2, hds.2.2.1, hds.2.2.2.1, hds.2.2.2.2⟩

/-- Orbit-to-cocycle lifting theorem: over a compact space $\Omega$, if every orbit sequence
$j \mapsto B(T^j\omega)$ admits `IsSeqDominatedSplittingFor` with uniform step $N > 0$, domination
factor $\lambda > 1$, and chordal separation $\delta > 0$ across all $\omega \in \Omega$, then the
cocycle $(T, B)$ admits a dynamical dominated splitting. -/
theorem hasDynDominatedSplitting_of_uniform_orbits {T : Ω ≃ₜ Ω} {B : C(Ω, Mat2ℂ)}
    {N : ℕ} {lam δ : ℝ} (hN : 0 < N) (hlam : 1 < lam) (hδ : 0 < δ)
    (horb : ∀ ω : Ω, ∃ Eu_ω Es_ω c_ω,
      IsSeqDominatedSplittingFor (fun j : ℤ ↦ B ((T ^ j) ω)) Eu_ω Es_ω N lam δ c_ω) :
    HasDynDominatedSplitting T B := by
  classical
  have hshift_one : ∀ {B₁ B₂ : ℤ → Mat2ℂ} {Eu_s Es_s : ℤ → CP1} {c₀ : ℝ},
      (∀ j, B₁ j = B₂ (j + 1)) → IsSeqDominatedSplittingFor B₂ Eu_s Es_s N lam δ c₀ →
      IsSeqDominatedSplittingFor B₁ (fun j ↦ Eu_s (j + 1)) (fun j ↦ Es_s (j + 1)) N lam δ c₀ :=
    fun {B₁ B₂ Eu_s Es_s c₀} hB₁₂ hds ↦ by
      obtain ⟨⟨hu, hs⟩, ⟨-, -, hd⟩, ⟨-, hsp⟩, ⟨hc₀, hn₀⟩⟩ := isSeqDominatedSplittingFor_iff.mp hds
      have hp : ∀ n j, seqCocycleProd B₁ n j = seqCocycleProd B₂ n (j + 1) := fun n j ↦ by
        induction n with
        | zero => rw [seqCocycleProd_zero, seqCocycleProd_zero]
        | succ n ih =>
          rw [seqCocycleProd_succ, seqCocycleProd_succ, ih, hB₁₂ (j + n),
            show j + (n : ℤ) + 1 = j + 1 + n by ring]
      exact isSeqDominatedSplittingFor_iff.mpr
        ⟨⟨isSubspaceInvariant_iff.mpr fun j ↦ by
            rw [hB₁₂ j]; simpa [add_assoc] using isSubspaceInvariant_iff.mp hu (j + 1),
          isSubspaceInvariant_iff.mpr fun j ↦ by
            rw [hB₁₂ j]; simpa [add_assoc] using isSubspaceInvariant_iff.mp hs (j + 1)⟩,
         ⟨hN, hlam, fun j u s hu_m hu hs_m hs ↦ hp N j ▸ hd (j + 1) u s hu_m hu hs_m hs⟩,
         ⟨hδ, fun j ↦ hsp (j + 1)⟩, ⟨hc₀, fun j ↦ hp N j ▸ hn₀ (j + 1)⟩⟩
  choose Eu_orb Es_orb c_orb hds_orb using horb
  let Eu : Ω → CP1 := fun ω ↦ Eu_orb ω 0; let Es : Ω → CP1 := fun ω ↦ Es_orb ω 0
  have hshift_eq : ∀ ω : Ω, Eu (T ω) = Eu_orb ω 1 ∧ Es (T ω) = Es_orb ω 1 := fun ω ↦ by
    have hstep_T : ∀ j : ℤ, B ((T ^ j) (T ω)) = B ((T ^ (j + 1)) ω) := fun j ↦ by
      rw [zpow_add, zpow_one, Homeomorph.mul_apply]
    have huniq := (hds_orb (T ω)).unique_directions (hshift_one hstep_T (hds_orb ω))
    exact ⟨by simpa [Eu] using congrFun huniq.1 0, by simpa [Es] using congrFun huniq.2 0⟩
  have hinv_u : IsDynSubspaceInvariant T B Eu := fun ω ↦ by
    rw [(hshift_eq ω).1]; simpa [Eu] using
      isSubspaceInvariant_iff.mp (isSeqDominatedSplittingFor_iff.mp (hds_orb ω)).1.1 0
  have hinv_s : IsDynSubspaceInvariant T B Es := fun ω ↦ by
    rw [(hshift_eq ω).2]; simpa [Es] using
      isSubspaceInvariant_iff.mp (isSeqDominatedSplittingFor_iff.mp (hds_orb ω)).1.2 0
  have hdom : ∀ ω u s, u ∈ (Eu ω).submodule → ‖u‖ = 1 →
      s ∈ (Es ω).submodule → ‖s‖ = 1 →
      lam * ‖op2 (dynCocycleProd T B N ω) s‖ < ‖op2 (dynCocycleProd T B N ω) u‖ :=
    fun ω u s hu_m hu hs_m hs ↦ by
      rw [dynCocycleProd_eq_seqCocycleProd_zero]
      exact (isSeqDominatedSplittingFor_iff.mp (hds_orb ω)).2.1.2.2 0 u s hu_m hu hs_m hs
  exact ⟨Eu, Es, N, lam, isDynDominatedSplittingFor_of_uniform_separation hinv_u hinv_s hN hlam
    hdom hδ fun ω ↦ (isSeqDominatedSplittingFor_iff.mp (hds_orb ω)).2.2.1.2 0⟩

end LiftingAndEquivalence

/-! ### Section 4: Non-vacuity and negative witnesses -/
section Witnesses

/-- Positive non-vacuity witness: over any topological dynamical system $(\Omega, T)$, the constant
diagonal cocycle $\mathrm{diag}(2, 1)$ admits a dynamical dominated splitting. -/
theorem hasDynDominatedSplitting_const_diagonal_two_one {Ω : Type*} [TopologicalSpace Ω]
    (T : Ω ≃ₜ Ω) :
    HasDynDominatedSplitting T (ContinuousMap.const Ω (Matrix.diagonal ![(2 : ℂ), 1])) := by
  let D : Mat2ℂ := Matrix.diagonal ![(2 : ℂ), 1]
  have h0 : ∀ c : ℂ, op2 D (c • euclidVec 1 0) = (2 * c) • euclidVec 1 0 := fun c ↦ by
    ext i; rw [Matrix.toEuclideanCLM_apply_apply]; fin_cases i <;> simp [D, Fin.sum_univ_two]
  have h1 : ∀ c : ℂ, op2 D (c • euclidVec 0 1) = c • euclidVec 0 1 := fun c ↦ by
    ext i; rw [Matrix.toEuclideanCLM_apply_apply]; fin_cases i <;> simp [D, Fin.sum_univ_two]
  refine ⟨fun _ ↦ Projectivization.mk ℂ (euclidVec 1 0) (by simp),
    fun _ ↦ Projectivization.mk ℂ (euclidVec 0 1) (by simp), 1, 3 / 2,
    ⟨continuous_const, continuous_const⟩, ⟨fun _ x hx ↦ ?_, fun _ x hx ↦ ?_⟩,
    Nat.one_pos, by norm_num, fun _ u s hu_m hu hs_m hs ↦ ?_⟩
  · rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩; exact ⟨2 * c, (h0 c).symm⟩
  · rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩; exact ⟨c, (h1 c).symm⟩
  · rw [dynCocycleProd_one]; rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
      at hu_m hs_m
    rcases hu_m with ⟨a, rfl⟩; rcases hs_m with ⟨b, rfl⟩
    have ha : ‖a‖ = 1 := by simpa [norm_smul, norm_euclidVec] using hu
    have hb : ‖b‖ = 1 := by simpa [norm_smul, norm_euclidVec] using hs
    change (3 / 2 : ℝ) * ‖op2 D (b • euclidVec 0 1)‖ < ‖op2 D (a • euclidVec 1 0)‖
    rw [h0, h1, norm_smul, norm_smul, norm_mul, ha, hb, norm_euclidVec, norm_euclidVec]; norm_num

/-- Negative witness: over any nonempty topological dynamical system $(\Omega, T)$, the constant
identity cocycle $\omega \mapsto I_2$ does not admit a dynamical dominated splitting. -/
theorem not_hasDynDominatedSplitting_const_one {Ω : Type*} [TopologicalSpace Ω] [Nonempty Ω]
    (T : Ω ≃ₜ Ω) : ¬ HasDynDominatedSplitting T (ContinuousMap.const Ω (1 : Mat2ℂ)) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›; rintro ⟨Eu, Es, N, lam, hds⟩
  have hprod : ∀ (n : ℕ) (ω : Ω),
      dynCocycleProd T (ContinuousMap.const Ω (1 : Mat2ℂ)) n ω = 1 := fun n ↦ by
    induction n with | zero => intro _; rfl | succ n ih => intro ω; simp [dynCocycleProd_succ, ih]
  have hdom := hds.2.2.2.2 ω₀ (unitVec (Eu ω₀)) (unitVec (Es ω₀))
    (unitVec_mem _) (unitVec_norm _) (unitVec_mem _) (unitVec_norm _)
  rw [hprod N ω₀, map_one, one_apply_eq_self, one_apply_eq_self, unitVec_norm, unitVec_norm,
    mul_one] at hdom
  linarith [hds.2.2.2.1]

/-- Concrete positive witness on the nontrivial compact metric space $S^1 \subset \mathbb{C}$ for
the constant diagonal cocycle $\mathrm{diag}(2, 1)$ over $(S^1, \mathrm{id})$. -/
theorem hasDynDominatedSplitting_sphere_const_diagonal_two_one :
    HasDynDominatedSplitting (Homeomorph.refl (Metric.sphere (0 : ℂ) 1))
      (ContinuousMap.const (Metric.sphere (0 : ℂ) 1) (Matrix.diagonal ![(2 : ℂ), 1])) :=
  hasDynDominatedSplitting_const_diagonal_two_one _

/-- Concrete negative witness on the nontrivial compact metric space $S^1 \subset \mathbb{C}$ for
the constant identity cocycle over $(S^1, \mathrm{id})$. -/
theorem not_hasDynDominatedSplitting_sphere_const_one :
    ¬ HasDynDominatedSplitting (Homeomorph.refl (Metric.sphere (0 : ℂ) 1))
      (ContinuousMap.const (Metric.sphere (0 : ℂ) 1) (1 : Mat2ℂ)) := by
  have : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
  exact not_hasDynDominatedSplitting_const_one _

end Witnesses
end PaperLib.DominatedSplitting
